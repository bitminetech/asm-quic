import Proofs.QuicTPReadX86ReadSites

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

def testLog (k : ReadKind) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (readOffset k),3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 3),2,[]⟩]

theorem testRange (k : ReadKind) (e : Loaded l a) (c : Children Cpu)
    (seg : Segment a.b (bytes s.mem) cur last wire)
    (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (readOffset k))
    (src : s.regs.rdi = cur) (bound : s.regs.rsi = last) :
    Route engine os.profile a.b c ((testLog k a.b).map Observation.step) s
      {read0 s with rip := a.b.entry + BitVec.ofNat 64 (readOffset k + if wire.length = 0 then 108 else 5)} := by
  let u := read0 s
  have p : u.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 3) := by
    change s.rip + 3 = _
    rw [pc,BitVec.add_assoc,BitVec.ofNat_add];rfl
  have path : Path engine os.profile a.b (testLog k a.b) s (read1 u) := by
    have r := (readPath0 k e f live pc).append (readPath1 k (s := u) e (f.sameMem rfl) live p)
    simpa [observe,testLog,pc,p] using r
  have scope : Scoped os.profile a.b (testLog k a.b) :=
    .cons (e.geometry.observed (d := readOffset k) (by rw [size os]; cases k <;> decide) (by decide) noAccess)
      (.cons (e.geometry.observed (d := readOffset k + 3) (by rw [size os]; cases k <;> decide) (by decide) noAccess) .empty)
  have cond : Cc.ae.eval u.flags = decide (last.toNat ≤ cur.toNat) := by
    change Cc.ae.eval (Flags.sub .q s.regs.rdi s.regs.rsi s.flags) = _
    rw [unsignedCarry,src,bound]
  have jump : u.rip + 2 + 103 = a.b.entry + BitVec.ofNat 64 (readOffset k + 108) := by
    rw [p]; simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have fall : u.rip + 2 = a.b.entry + BitVec.ofNat 64 (readOffset k + 5) := by
    rw [p]; simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r := Route.block (c := c) path scope
  have hi := seg.size
  unfold read1 at r
  rw [cond] at r
  by_cases done : wire.length = 0
  · simp only [done,if_true,show last.toNat ≤ cur.toNat by omega,decide_true] at r ⊢
    have canon : canonical (a.b.entry + BitVec.ofNat 64 (readOffset k+108)) = true := (e.executable _ (e.geometry.site (d := readOffset k + 108) (by rw [size os];cases k <;> decide))).2
    rw [jump,Cpu.setRipChecked,if_pos canon] at r
    exact r
  · simp only [done,if_false,show ¬last.toNat ≤ cur.toNat by omega,decide_false,Bool.false_eq_true,fall] at r ⊢
    exact r

end Quic.TPRead.X86_64
