import Expected.QuicSetLossTimerRFCRISCV64CreditComparison
import Proofs.QuicSetLossTimerAmplification

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64

theorem credit_comparison_equal : CreditComparisonExpected := by
  intro received sent
  have receivedBound := received.isLt
  have sentBound := sent.isLt
  have highBound : 3 * received.toNat / 2^64 < 2^64 := by omega
  have low : (sent + (1200 : Word)).toNat = (sent.toNat + 1200) % 2^64 := by
    rw [BitVec.toNat_add]
    rfl
  have carry : (creditCarry sent).toNat = (sent.toNat + 1200) / 2^64 := by
    unfold creditCarry
    rw [low]
    split
    · change 1 = _; omega
    · change 0 = _; omega
  have high : (highProduct received).toNat = (3 * received.toNat) / 2^64 := by
    simp only [highProduct, BitVec.toNat_ofNat, Nat.mod_eq_of_lt highBound]
  rw [← amplificationComparison received sent]
  unfold amplificationWordComparison datagramSize
  rw [← BitVec.toNat_inj, carry, high, low]
  rfl

end Quic.SetLossTimer.RFC9002.RISCV64
