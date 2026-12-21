import Proofs.QuicFramesOutX86AckMove

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt written)
variable {n : Nat} {flags : UInt64}

def ackResetLog (b : Buffers) : List Event :=
  [⟨b.entry+258,8,[(.write,b.sprec+40,8)]⟩,
   ⟨b.entry+266,8,[(.write,b.sprec+48,8)]⟩]

theorem ackResetScope (e : Loaded l a) : Scoped os.profile a.b (ackResetLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 258)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.sprec+40,8)) (Field.write a.b os.profile .count))) ?_
  refine Scoped.cons (g.observed (d := 266)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.sprec+48,8)) (Field.write a.b os.profile .deadline))) ?_
  exact .empty

def resetTime (m : Bytes) (b : Buffers) :=
  written (written m (b.sprec+40) 0) (b.sprec+48) 18446744073709551615

theorem ackReset (e : Loaded l a) (h : Active a s 258 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)) :
    ∃ t, Path engine os.profile a.b (ackResetLog a.b) s t ∧ Active a t 274 n ∧
      Installed os.profile a.b (resetTime m a.b) (bytes t.mem) (dataSlots a) := by
  have g := e.geometry
  have p0 : s.rip = a.b.entry+258 := h.pc
  have wr0 : writes os.profile a.b (a.b.sprec+40) 8 := Field.write a.b os.profile .count
  let u1 := inst258 s
  have r0 := at_inst258 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,8,[(.write,s.regs.r14+40,8)]⟩] s u1 at r0
  rw [p0,h.sprec] at r0
  obtain ⟨fr0,mem0⟩ := store_at e h.frame (t := u1) (w := 0) wr0
    (by rw [← h.sprec] <;> rfl)
  have p1 : u1.rip = a.b.entry+266 := by
    change s.rip+8 = _
    rw [p0,BitVec.add_assoc];rfl
  have bank0 := bank.writeState g (Field.valid g .count) mem0
  have wr1 : writes os.profile a.b (a.b.sprec+48) 8 := Field.write a.b os.profile .deadline
  let u2 := inst266 u1
  have r1 := at_inst266 (s := u1) e fr0 h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,8,[(.write,s.regs.r14+48,8)]⟩] u1 u2 at r1
  rw [p1,h.sprec] at r1
  obtain ⟨fr1,mem1⟩ := store_at e fr0 (t := u2) (w := 18446744073709551615) wr1
    (by rw [← h.sprec] <;> rfl)
  have p2 : u2.rip = a.b.entry+274 := by
    change u1.rip+8 = _
    rw [p1,BitVec.add_assoc];rfl
  have bank1 := bank0.writeState g (Field.valid g .deadline) mem1
  exact ⟨u2,r0.append r1,⟨fr1,p2,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank1⟩

end Quic.FramesOut.X86_64
