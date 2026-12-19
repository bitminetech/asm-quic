import Expected.QuicOnLossTimerDetectorText
import Proofs.QuicOnLossTimerDetectorArgs
import Proofs.QuicOnLossTimerTimerInputs

namespace Quic.OnLossTimer.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (submem subinside subvalid)
open Quic.DetectLoss.Registered (totalSize)

variable {p : Profile} {b : Buffers} {l : Load p} {d : Calls p}

theorem Bound.detectEntry (h : Bound l d b) : (d 1).actualEntry = b.child .detect := by
  have kind : (callSite p 1).kind = .detect := by cases p <;> rfl
  rw [← h.located.child,kind]

theorem Bound.detectReturn (h : Bound l d b) :
    (detector p b).ret = DetectLoss.Registered.continuation (d 1) :=
  (resume h.links h.located h.entry 1).symm

theorem detectBase (p : Profile) (b : Buffers) :
    ((detector p b).stackWrite p).base = b.stackBase p := by
  change b.childSP p - BitVec.ofNat 64 (totalSize p) = b.stackBase p
  unfold Buffers.childSP Buffers.fp Buffers.stackBase writable borrowed
  rw [BitVec.ofNat_add,BitVec.ofNat_add]
  bv_omega

namespace Geometry
variable (g : Geometry p b)
include g

theorem detectSpace : totalSize p ≤ (b.childSP p).toNat := by
  have := g.below
  unfold writable borrowed at this
  rw [g.child_nat,g.fp_nat]
  omega

theorem detectArgs : inside (b.stack p) (b.work p) 16 := by
  rw [work_eq]
  exact inStack (g.frameWord (by cases p <;> decide) (by decide))

theorem detectRead : inside (b.stack p) ((detector p b).stackRead p).base (totalSize p + p.stack) := by
  rw [DetectLoss.Registered.Buffers.stackRead]
  dsimp only
  rw [detectBase]
  unfold inside Buffers.stack
  dsimp only
  unfold writable borrowed
  omega

theorem detectWrite {v : Address} (hit : ((detector p b).stackWrite p).Contains v) :
    privateStack p b v := by
  have endSlot := hit.2
  rw [detectBase] at endSlot
  change v.toNat < (b.stackBase p).toNat + totalSize p at endSlot
  have begin := hit.1
  rw [detectBase] at begin
  have below := g.below
  unfold writable borrowed at below
  refine ⟨⟨begin,?_⟩,?_⟩
  · change v.toNat < (b.stackBase p).toNat + writable p
    unfold writable borrowed
    omega
  · rw [g.fp_nat]
    rw [g.stack_nat] at endSlot
    unfold writable borrowed at endSlot
    omega

theorem detectApart : (detector p b).input.Disjoint ((detector p b).stackRead p) := by
  intro v h k
  have left : (b.work p).toNat ≤ v.toNat := h.1
  have right : v.toNat < ((detector p b).stackWrite p).base.toNat + (totalSize p + p.stack) := k.2
  rw [detectBase,g.stack_nat] at right
  rw [g.work_nat,g.fp_nat] at left
  have below := g.below
  unfold writable borrowed at below right
  omega

theorem detectLayout (text : DetectorText p b) :
    DetectLoss.Registered.Geometry p (detector p b) := by
  refine ⟨⟨g.stateAlign,g.work.aligned⟩,g.detectSpace,g.state,subvalid g.stack g.detectArgs,
    subvalid g.stack g.detectRead,text.valid,?_,?_,g.detectApart,?_,?_⟩
  · exact fun v state args => g.stateApart (by simp) v state (submem g.detectArgs args)
  · exact fun v state stk => g.stateApart (by simp) v state (submem g.detectRead stk)
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact text.state
    · exact fun v args => text.stack v (submem g.detectArgs args)
    · exact fun v stk => text.stack v (submem g.detectRead stk)
  · exact text.caller _ (g.resumeInside 1)

end Geometry
end Quic.OnLossTimer.Registered
