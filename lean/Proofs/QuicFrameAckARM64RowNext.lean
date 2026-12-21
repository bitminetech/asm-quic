import Proofs.QuicFrameAckARM64RowStore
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

def rowNextLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+484,4,[]⟩,
   ⟨b.entry+488,4,[]⟩,
   ⟨b.entry+492,4,[]⟩]

theorem rowNextScope (e : Loaded l a) : Scoped os.profile a.b (rowNextLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 484)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 488)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 492)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem rowNext (e : Loaded l a) {q : Input} {u0 : Arm64.State} {m : Bytes} {ys : Slots}
    {count index lo : Nat} {cur last : Address}
    (act : Active a q u0 484)
    (bank : Working os.profile a.b m (bytes u0.mem) (held a) ys)
    (cursor : reg u0 20 = cur) (stop : reg u0 21 = last)
    (num : reg u0 24 = BitVec.ofNat 64 (count+1)) (low : reg u0 25 = BitVec.ofNat 64 lo)
    (idx : reg u0 26 = BitVec.ofNat 64 index) :
    ∃ t, Path engine os.profile a.b (rowNextLog os a.b) u0 t ∧
      Active a q t 320 ∧
      Working os.profile a.b m (bytes t.mem) (loopSlots a count lo (index+1)) ys ∧
      reg t 20 = cur ∧ reg t 21 = last ∧
      reg t 24 = BitVec.ofNat 64 count ∧ reg t 25 = BitVec.ofNat 64 lo ∧
      reg t 26 = BitVec.ofNat 64 (index+1) := by
  have inc : BitVec.ofNat 64 index + 1 = BitVec.ofNat 64 (index+1) := by rw [BitVec.ofNat_add];rfl
  have dec : BitVec.ofNat 64 (count+1) - 1 = BitVec.ofNat 64 count := by
    rw [BitVec.ofNat_add];exact BitVec.add_sub_cancel _ _
  have p0 := act.pc
  have r0 := at_inst484 (s := u0) e act.frame act.live p0
  let u1 := inst484 u0
  have p1 : u1.pc = a.b.entry+488 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst488 (s := u1) e act.frame act.live p1
  let u2 := inst488 u1
  have p2 : u2.pc = a.b.entry+492 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst492 (s := u2) e act.frame act.live p2
  have tgt : u2.pc+(-172) = a.b.entry+320 := by
    rw [p2,BitVec.add_assoc];rfl
  rw [inst492,tgt] at r2
  refine ⟨_,r0.append (r1.append (r2)),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,bank,cursor,stop,?_,low,?_⟩
  · change reg u0 24 - 1 = _
    rw [num,dec]
  · change reg u0 26 + 1 = _
    rw [idx,inc]

end Quic.FrameAck.ARM64
