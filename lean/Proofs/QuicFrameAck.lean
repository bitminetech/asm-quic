import Expected.QuicFrameAck

namespace Quic.FrameAck.Proof

theorem callerPartition : Expected.CallerPartition := by
  intro first last order endWithin
  simp [Expected.wireBase, Expected.wireSize, Expected.scratchBase,
    Expected.rangeBase, Expected.scratchSize] at endWithin ⊢
  omega

theorem plaintextCapacity : Expected.PlaintextCapacity := by
  intro additional bytes hmin hmax
  change additional + 1 ≤ 763
  omega

theorem storeBounds : Expected.StoreBounds := by
  intro index h
  change index < 763 at h
  unfold Expected.rangeBase Expected.scratchSize Expected.scratchBase
  omega

theorem rangeBounds : Expected.RangeBounds := by
  intro prior gap length
  omega

theorem descending : Expected.Descending := by
  intro prior gap length h
  omega

theorem confirmedDelay : Expected.ConfirmedDelay := by
  intro encoded exp cap hcap
  unfold delayMicros
  omega

theorem unconfirmedDelay : Expected.UnconfirmedDelay := by
  intro encoded exp latest minimum hlatest
  unfold delayMicros
  by_cases hfit : encoded * 2^exp ≤ wordMax
  · rw [Nat.min_eq_right hfit]
  · rw [Nat.min_eq_left (by omega)]
    rw [if_neg (by omega), if_neg (by omega)]

theorem saturatingShift : Expected.SaturatingShift := by
  intro encoded exp _
  dsimp only
  have hshift : (encoded <<< exp).toNat = (encoded.toNat * 2^exp) % 2^64 := by
    simp [Nat.shiftLeft_eq]
  have hback : (encoded <<< exp >>> exp).toNat =
      ((encoded.toNat * 2^exp) % 2^64) / 2^exp := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hshift]
  have hpositive : 0 < 2^exp := Nat.pow_pos (by decide)
  by_cases hfit : encoded.toNat * 2^exp < 2^64
  · rw [Nat.mod_eq_of_lt hfit] at hback
    have hround : encoded <<< exp >>> exp = encoded :=
      BitVec.eq_of_toNat_eq (hback.trans (Nat.mul_div_cancel _ hpositive))
    rw [if_pos hround, hshift, Nat.mod_eq_of_lt hfit]
    unfold delayMicros wordMax
    rw [Nat.min_eq_right (by omega)]
  · have hround : encoded <<< exp >>> exp ≠ encoded := by
      intro heq
      rw [heq] at hback
      have hlo := Nat.div_mul_le_self ((encoded.toNat * 2^exp) % 2^64) (2^exp)
      rw [← hback] at hlo
      have hmod := Nat.mod_lt (encoded.toNat * 2^exp) (by decide : 0 < 2^64)
      omega
    rw [if_neg hround]
    unfold delayMicros wordMax
    rw [Nat.min_eq_left (by omega)]

end Quic.FrameAck.Proof
