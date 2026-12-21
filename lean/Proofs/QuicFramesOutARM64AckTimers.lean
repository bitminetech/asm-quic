import Proofs.QuicFramesOutARM64AckMove

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt written)
variable {n : Nat} {flags : UInt64}

def ackResetLog (b : Buffers) : List Event :=
  [⟨b.entry+228,4,[(.write,b.sprec+40,8)]⟩,
   ⟨b.entry+232,4,[]⟩,
   ⟨b.entry+236,4,[(.write,b.sprec+48,8)]⟩]

theorem ackResetScope (e : Loaded l a) : Scoped os.profile a.b (ackResetLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 228)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.sprec+40,8)) (Field.write a.b os.profile .count))) ?_
  refine Scoped.cons (g.observed (d := 232)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 236)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.sprec+48,8)) (Field.write a.b os.profile .deadline))) ?_
  exact .empty

def resetTime (m : Bytes) (b : Buffers) :=
  written (written m (b.sprec+40) 0) (b.sprec+48) 18446744073709551615

theorem ackReset (e : Loaded l a) (h : Active a s 228 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)) :
    ∃ t, Path engine os.profile a.b (ackResetLog a.b) s t ∧ Active a t 240 n ∧
      Installed os.profile a.b (resetTime m a.b) (bytes t.mem) (dataSlots a) := by
  have g := e.geometry
  have p0 : s.pc = a.b.entry+228 := h.pc
  have wr0 : writes os.profile a.b (a.b.sprec+40) 8 := Field.write a.b os.profile .count
  let u1 := inst228 s
  have r0 := at_inst228 (s := s) e h.frame h.live p0 (h.frame.write e _ _ (by change writes os.profile a.b (reg s 26+40) 8;rw [h.sprec];exact wr0))
  change Path engine os.profile a.b [⟨a.b.entry+228,4,[(.write,reg s 26+40,8)]⟩] s u1 at r0
  rw [h.sprec] at r0
  obtain ⟨fr0,mem0⟩ := store_at e h.frame (t := u1) (w := 0) wr0
    (by rw [← h.sprec] <;> rfl)
  have p1 : u1.pc = a.b.entry+232 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have bank0 := bank.writeState g (Field.valid g .count) mem0
  let u2 := inst232 u1
  have r1 := at_inst232 (s := u1) e fr0 h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+232,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+236 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have wr2 : writes os.profile a.b (a.b.sprec+48) 8 := Field.write a.b os.profile .deadline
  let u3 := inst236 u2
  have r2 := at_inst236 (s := u2) e fr0 h.live p2 (fr0.write e _ _ (by change writes os.profile a.b (reg s 26+48) 8;rw [h.sprec];exact wr2))
  change Path engine os.profile a.b [⟨a.b.entry+236,4,[(.write,reg s 26+48,8)]⟩] u2 u3 at r2
  rw [h.sprec] at r2
  obtain ⟨fr2,mem2⟩ := store_at e fr0 (t := u3) (w := 18446744073709551615) wr2
    (by rw [← h.sprec] <;> rfl)
  have p3 : u3.pc = a.b.entry+240 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have bank2 := bank0.writeState g (Field.valid g .deadline) mem2
  exact ⟨u3,r0.append (r1.append r2),⟨fr2,p3,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,bank2⟩

end Quic.FramesOut.ARM64
