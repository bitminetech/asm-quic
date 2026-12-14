import Expected.QuicSetLossTimerRFCARM64Carry

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64

private theorem subtractCarry (left right : Word) (carry : Bool) :
    (AddWithCarry64 left (~~~right) carry).2.c =
      decide (right.toNat + (if carry then 0 else 1) ≤ left.toNat) := by
  simp only [AddWithCarry64, BitVec.msb_eq_decide, BitVec.toNat_add,
    BitVec.toNat_setWidth, BitVec.toNat_not, Nat.reducePow]
  split <;> simp only [BitVec.toNat_ofNat, decide_eq_decide] <;> omega

theorem carryChain : CarryChainExpected := by
  intro leftHigh leftLow rightHigh rightLow
  change (!(AddWithCarry64 leftHigh (~~~rightHigh)
    (AddWithCarry64 leftLow (~~~rightLow) true).2.c).2.c) = _
  rw [subtractCarry, subtractCarry]
  simp only [if_true, Nat.add_zero]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, BitVec.lt_def]
  rw [← BitVec.toNat_inj]
  by_cases h : rightLow.toNat ≤ leftLow.toNat
  · simp [h]
    omega
  · simp [h]
    omega

theorem creditWords : CreditWordsExpected := by
  intro rx tx
  simp [AddWithCarry64, BitVec.msb_eq_decide, datagramSize, Nat.shiftRight_eq_div_pow]
  constructor
  · omega
  · constructor
    · have bounded : rx.toNat * 3 < 2 ^ 128 := by omega
      rw [Nat.mod_eq_of_lt bounded]
      have highBounded : rx.toNat * 3 / 2 ^ 64 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt highBounded]
      omega
    · constructor
      · omega
      · split <;> simp <;> omega

end Quic.SetLossTimer.RFC9002.ARM64
