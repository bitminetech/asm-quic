import Proofs.QuicCheckEventImages
import Proofs.QuicCheckEventPlan

namespace Quic.CheckEvent
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
set_option linter.unusedSimpArgs false
open Plan Exit

private theorem atKind (r : Nat) (f : Fields) :
    (planK1 r f).value f = if body f then 1 else 0 := by
  unfold body
  generalize hk : (f 8).toNat = k
  match k with
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 0 | _+8 =>
    simp only [planK1,planK2,planK3,planK4,planK5,planK6,planK7,hk,
      planDatagram,planCount,planPayload,planDial,planPeer,planOpenSize,planWrite,planLength,
      planCloseSize,planCode,planBadCode,Plan.value]
    simp [Plan.value, Exit.value,CheckAddr.word,CheckAddr.valid]
    all_goals repeat' first | rfl | simp [Plan.value, Exit.value,CheckAddr.word,CheckAddr.valid, *] | split | omega

theorem correct (r : Nat) (fields : Fields) :
    (planRoom r (bounded r fields)).value (bounded r fields) = reference r fields := by
  unfold reference
  generalize bounded r fields = f
  simp only [planRoom,planSize,planAligned,planFits,Plan.value]
  repeat' first | rfl | simp [Plan.value,Exit.value,atKind, *] | split | omega

end Quic.CheckEvent
