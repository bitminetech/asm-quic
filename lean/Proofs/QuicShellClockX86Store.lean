import Proofs.QuicShellClockX86Sample

namespace Quic.ShellTime.X86_64
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open ClockProof (engine model)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


theorem storeTime (g : Geometry .clock (profile os) p) (h : Active os p s t)
    (a v : Word) (fits : inside (p.buffer .clock) a 8) :
    Active os p s {t with mem := t.mem.writeSize .q a v} ∧
    (t.mem.writeSize .q a v).readSize .q a = v := by
  have frame := MemoryFrame.word (allowed := transient os p) t.mem a v
    (fun i hi => .inr (offset_in g.buffer fits hi))
  exact ⟨⟨⟨MemoryFrame.trans h.broad (transientFrame frame),Stored.extend g h.stored frame,
    h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.error⟩,Quic.DerIntGet.X86_64.readWordWrite _ _ _⟩

theorem storeNow (g : Geometry .clock (profile os) p) (h : Active os p s t) (now : Word) :
    Active os p s {t with mem := t.mem.writeSize .q p.arg now} ∧
    (t.mem.writeSize .q p.arg now).readSize .q p.arg = now :=
  storeTime g h _ _ ⟨Nat.le_refl _,Nat.add_le_add_left (show 8 ≤ 48 by decide) _⟩

theorem storeUnix (g : Geometry .clock (profile os) p) (h : Active os p s t) (unix : Word) :
    Active os p s {t with mem := t.mem.writeSize .q (p.arg+8) unix} ∧
    (t.mem.writeSize .q (p.arg+8) unix).readSize .q (p.arg+8) = unix ∧
    (t.mem.writeSize .q (p.arg+8) unix).readSize .q p.arg = t.mem.readSize .q p.arg := by
  have fits : inside (p.buffer .clock) (p.arg+8) 8 :=
    inside_offset g.buffer (d := 8) (w := 8) (by change 8+8 ≤ 48;decide) (by decide)
  obtain ⟨active,seen⟩ := storeTime g h _ unix fits
  refine ⟨active,seen,?_⟩
  have frame := MemoryFrame.word (allowed := fun x => ∃ i < 8, x = p.arg+8+BitVec.ofNat 64 i)
    t.mem (p.arg+8) unix (fun i hi => ⟨i,hi,rfl⟩)
  apply MemoryFrame.read64 frame
  rintro i hi ⟨j,hj,eq⟩
  have right : p.arg+8+BitVec.ofNat 64 j = plus p.arg (8+j) := by
    rw [plus,BitVec.ofNat_add,BitVec.add_assoc];rfl
  change plus p.arg i = _ at eq
  rw [right] at eq
  have bad := congrArg BitVec.toNat eq
  rw [Clock.bufferOffset g (by omega),Clock.bufferOffset g (by omega)] at bad
  omega

end Quic.ShellTime.X86_64
