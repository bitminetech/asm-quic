import Proofs.QuicFramesOutARM64ClearAck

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

def ackMoveLog (b : Buffers) : List Event :=
  [⟨b.entry+220,4,[]⟩,
   ⟨b.entry+224,4,[]⟩]

theorem ackMoveScope (e : Loaded l a) : Scoped os.profile a.b (ackMoveLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 220)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 224)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem ackMove (e : Loaded l a) (h : Active a s 220 0)
    (value : reg s 9 = ackValue a.b) (nonzero : ackValue a.b ≠ 0) :
    ∃ t, Path engine os.profile a.b (ackMoveLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t 228 (ackPayload a.b).length := by
  let u := inst220 s
  have r0 := at_inst220 e h.frame h.live h.pc
  have p1 : u.pc = a.b.entry+224 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  let t := inst224 u
  have r1 := at_inst224 (s := u) e h.frame h.live p1
  have pc : t.pc = a.b.entry+228 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have cursor : reg t 21 = a.b.atByte (ackPayload a.b).length := by
    change reg s 22 - 1184 + reg s 9 = _
    rw [h.limit,ackOutput,value,ackCursor nonzero]
  exact ⟨t,r0.append r1,rfl,⟨h.frame,pc,h.sp,h.arena,h.packet,h.connection,cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩

end Quic.FramesOut.ARM64
