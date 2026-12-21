import Proofs.QuicFrameAckARM64RowCheck
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckARM64PairSites
import Proofs.QuicFrameAckARM64SaveFrame

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def rowLocateLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+476,4,[]⟩]

theorem rowLocateScope (e : Loaded l a) : Scoped os.profile a.b (rowLocateLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 476)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

open Quic.OnAck.Registered (pairShift)

theorem rowLocate (e : Loaded l a) {q : Input} {u0 : Arm64.State} {index : Nat}
    (act : Active a q u0 476)
    (pos : reg u0 26 = BitVec.ofNat 64 index) :
    ∃ t, Path engine os.profile a.b (rowLocateLog os a.b) u0 t ∧
      Active a q t 480 ∧ bytes t.mem = bytes u0.mem ∧
      reg t 13 = workAt a.b (rowOffset index) ∧
      reg t 20 = reg u0 20 ∧
      reg t 21 = reg u0 21 ∧
      reg t 24 = reg u0 24 ∧
      reg t 25 = reg u0 25 ∧
      reg t 26 = reg u0 26 ∧
      reg t 12 = reg u0 12 := by
  have p0 := act.pc
  have r0 := at_inst476 (s := u0) e act.frame act.live p0
  let u1 := inst476 u0
  have p1 : u1.pc = a.b.entry+480 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  refine ⟨u1,r0,⟨act.frame,p1,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  change reg u0 23 + (reg u0 26 <<< 4) = _
  rw [act.ranges,pos,pairShift,rowAddress]

end Quic.FrameAck.ARM64
