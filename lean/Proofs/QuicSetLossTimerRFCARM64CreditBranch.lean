import Expected.QuicSetLossTimerRFCARM64CreditBranch
import Proofs.QuicSetLossTimerRFCARM64Carry
import Proofs.QuicSetLossTimerAmplification

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64

theorem creditBranch : CreditBranchExpected := by
  intro rx tx
  dsimp only
  rw [carryChain]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rcases creditWords rx tx with ⟨low, high, neededLow, neededHigh⟩
  simp only [BitVec.lt_def]
  rw [← BitVec.toNat_inj, low, high, neededLow, neededHigh]
  exact amplificationComparison rx tx

end Quic.SetLossTimer.RFC9002.ARM64
