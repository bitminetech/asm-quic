import Proofs.QuicTPReadX86ClearSites
import Proofs.QuicTPReadEraseCID

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}



variable {yes : Bool}

def eraseStart (_ : Identity) : Nat := 1260

def toClearLog (k : Identity) (b : Buffers) : List Event :=
  match k with
  | .original => [⟨b.entry+960,5,[]⟩]
  | .initial => [⟨b.entry+1165,2,[]⟩]
  | .retry => []

theorem toClear (e : Loaded l a) (c : Children Cpu)
    (back : CIDBack a s (cidOffset k + 5) cur last wire q yes) :
    ∃ t, Route engine os.profile a.b c ((toClearLog k a.b).map Observation.step) s t ∧
      CIDBack a t (eraseStart k) cur last wire q yes := by
  have h := back.loop
  cases k with
  | original =>
    have pc : s.rip = a.b.entry + 960 := h.pc
    have step := clearOpStep0 e h.frame h.live pc
    have scope : Scoped os.profile a.b (toClearLog .original a.b) :=
      .cons (e.geometry.observed (d := 960) (by rw [size os];decide) (by decide) noAccess) .empty
    have path : Path engine os.profile a.b (toClearLog .original a.b) s (clearOp0 s) := by
      simpa [observe,pc,toClearLog] using step
    have run := Route.block (c := c) path scope
    have target : s.rip + 5 + 295 = a.b.entry + 1260 := by
      rw [pc];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1260) = true :=
      (e.executable _ (e.geometry.site (d := 1260) (by rw [size os];decide))).2
    rw [clearOp0,target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,back.finish,back.result⟩
  | initial =>
    have pc : s.rip = a.b.entry + 1165 := h.pc
    have step := clearOpStep1 e h.frame h.live pc
    have scope : Scoped os.profile a.b (toClearLog .initial a.b) :=
      .cons (e.geometry.observed (d := 1165) (by rw [size os];decide) (by decide) noAccess) .empty
    have path : Path engine os.profile a.b (toClearLog .initial a.b) s (clearOp1 s) := by
      simpa [observe,pc,toClearLog] using step
    have run := Route.block (c := c) path scope
    have target : s.rip + 2 + 93 = a.b.entry + 1260 := by
      rw [pc];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1260) = true :=
      (e.executable _ (e.geometry.site (d := 1260) (by rw [size os];decide))).2
    rw [clearOp1,target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,back.finish,back.result⟩
  | retry => exact ⟨_,.block (.nil _) Scoped.empty,back⟩

theorem CIDBack.clearWord {off next n d : Nat}
    (h : CIDBack a s off cur last wire q yes) (e : Loaded l a)
    (zero : cleared os.profile a.b (bytes s.mem) n)
    (small : n < 4) (whereAt : d = stageOffset os.profile - 64 + 8*n)
    (pc : t.rip = a.b.entry + BitVec.ofNat 64 next)
    (same : t = {s with rip := t.rip,mem := t.mem})
    (store : t.mem = s.mem.writeSize .q (cell os.profile a.b d) 0) :
    CIDBack a t next cur last wire q yes ∧ cleared os.profile a.b (bytes t.mem) (n+1) := by
  have pos : d = 32 + 8*n := by cases os <;> exact whereAt
  have bound : d+8 ≤ stageOffset os.profile := by cases os <;> simp only [Quic.HeapAlloc.X86_64.OS.profile,stageOffset] <;> omega
  have al : d%8 = 0 := by omega
  have b := h.loop
  have fit : d+8 ≤ frame os.profile := by cases os <;> simp only [Quic.HeapAlloc.X86_64.OS.profile,frame] <;> omega
  obtain ⟨f,storeBytes⟩ := store_at (t := t) e b.frame (.inr (e.geometry.frameWord fit (by decide))) store
  obtain ⟨done,result,finish⟩ := cleared.next e.geometry zero small whereAt storeBytes
  rw [show resultOffset os.profile = 80 by cases os <;> rfl] at result
  obtain ⟨mem,_⟩ := b.mem.spill e.geometry bound al (by intro i hi;simp [saved] at hi;omega) storeBytes
  refine ⟨⟨⟨f,?_,pc,?_,?_,?_,?_,?_,?_,?_,mem⟩,finish.trans h.finish,result.trans h.result⟩,done⟩
  all_goals rw [same]
  · exact b.live
  · exact b.sp
  · exact b.conn
  · exact b.cursor
  · exact b.stop
  · exact b.stage
  · exact b.df
  · exact b.ambient

end Quic.TPRead.X86_64
