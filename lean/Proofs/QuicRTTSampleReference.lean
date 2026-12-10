import Requirements.QuicRTTSample

namespace Quic.RTTSample

theorem minWordNat (a b : Word) : (minWord a b).toNat = min a.toNat b.toNat := by
  unfold minWord
  split <;> omega

theorem delayNat (c : Bool) (d m : Word) :
    (cappedDelay c d m).toNat = (if c then min d.toNat m.toNat else d.toNat) := by
  cases c <;> simp [cappedDelay, minWordNat]

theorem adjustedNat (a m d : Word) (h : m.toNat ≤ a.toNat) :
    (adjustedSample a m d).toNat = if m.toNat + d.toNat ≤ a.toNat then a.toNat - d.toNat else a.toNat := by
  have eq (x y : Word) (le : y.toNat ≤ x.toNat) : (x - y).toNat = x.toNat - y.toNat := by
    rw [BitVec.toNat_sub_of_le le]
  unfold adjustedSample
  rw [eq a m h]
  split
  · rw [if_neg (by omega)]
  · rw [if_pos (by omega), eq a d (by omega)]

theorem differenceNat (a b : Word) :
    (difference a b).toNat = max a.toNat b.toNat - min a.toNat b.toNat := by
  unfold difference
  split
  · rename_i h
    rw [BitVec.toNat_sub_of_le (show a.toNat ≤ b.toNat by omega)]
    omega
  · rename_i h
    rw [BitVec.toNat_sub_of_le (show b.toNat ≤ a.toNat by omega)]
    omega

private theorem weightedNatFour (a b : Word) :
    (weighted 2 3 a b).toNat = (3 * a.toNat + b.toNat) / 4 := by
  have ar : (a &&& 3#64).toNat = a.toNat % 4 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod a.toNat 2
  have br : (b &&& 3#64).toNat = b.toNat % 4 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod b.toNat 2
  have ha := a.isLt
  have hb := b.isLt
  have sh (x : Word) : (x >>> (2 : Nat)).toNat = x.toNat / 4 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have left : (a - (a >>> (2 : Nat))).toNat = a.toNat - a.toNat / 4 := by
    rw [BitVec.toNat_sub_of_le (show (a >>> (2 : Nat)).toNat ≤ a.toNat by rw [sh]; omega), sh]
  unfold weighted
  change ((a - (a >>> (2 : Nat)) + (b >>> (2 : Nat))) -
    (if (b &&& 3#64).toNat < (a &&& 3#64).toNat then 1 else 0)).toNat = _
  rw [ar, br]
  have add : (a - (a >>> (2 : Nat)) + (b >>> (2 : Nat))).toNat =
      a.toNat - a.toNat / 4 + b.toNat / 4 := by
    rw [BitVec.toNat_add, left, sh, Nat.mod_eq_of_lt]
    omega
  split
  · rw [BitVec.toNat_sub_of_le (by change 1 ≤ (a - (a >>> (2 : Nat)) + (b >>> (2 : Nat))).toNat; rw [add]; omega), add]
    change a.toNat - a.toNat / 4 + b.toNat / 4 - 1 = _
    omega
  · change ((a - (a >>> (2 : Nat)) + (b >>> (2 : Nat))) - 0#64).toNat = _
    rw [BitVec.sub_zero, add]
    omega

private theorem weightedNatEight (a b : Word) :
    (weighted 3 7 a b).toNat = (7 * a.toNat + b.toNat) / 8 := by
  have ar : (a &&& 7#64).toNat = a.toNat % 8 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod a.toNat 3
  have br : (b &&& 7#64).toNat = b.toNat % 8 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod b.toNat 3
  have ha := a.isLt
  have hb := b.isLt
  have sh (x : Word) : (x >>> (3 : Nat)).toNat = x.toNat / 8 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have left : (a - (a >>> (3 : Nat))).toNat = a.toNat - a.toNat / 8 := by
    rw [BitVec.toNat_sub_of_le (show (a >>> (3 : Nat)).toNat ≤ a.toNat by rw [sh]; omega), sh]
  unfold weighted
  change ((a - (a >>> (3 : Nat)) + (b >>> (3 : Nat))) -
    (if (b &&& 7#64).toNat < (a &&& 7#64).toNat then 1 else 0)).toNat = _
  rw [ar, br]
  have add : (a - (a >>> (3 : Nat)) + (b >>> (3 : Nat))).toNat =
      a.toNat - a.toNat / 8 + b.toNat / 8 := by
    rw [BitVec.toNat_add, left, sh, Nat.mod_eq_of_lt]
    omega
  split
  · rw [BitVec.toNat_sub_of_le (by change 1 ≤ (a - (a >>> (3 : Nat)) + (b >>> (3 : Nat))).toNat; rw [add]; omega), add]
    change a.toNat - a.toNat / 8 + b.toNat / 8 - 1 = _
    omega
  · change ((a - (a >>> (3 : Nat)) + (b >>> (3 : Nat))) - 0#64).toNat = _
    rw [BitVec.sub_zero, add]
    omega

theorem firstEstimate (e : Estimator) (c : Bool) (m l d now : Word) (h : e.first = unset) :
    transition e c m l d now = ⟨l, l, l, l >>> (1 : Nat), now⟩ := by
  simp only [transition, h, if_pos, Estimator.mk.injEq, true_and, and_true]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt
    (show l.toNat / 2 < 2 ^ 64 by have := l.isLt; omega)]

theorem laterEstimate (e : Estimator) (c : Bool) (m l d now : Word) (h : e.first ≠ unset) :
    let low := minWord l e.minimum
    let adjusted := adjustedSample l low (cappedDelay c d m)
    transition e c m l d now =
      ⟨l, low, weighted 3 7 e.smoothed adjusted,
        weighted 2 3 e.variance (difference e.smoothed adjusted), e.first⟩ := by
  simp only [transition, h, ite_false, Estimator.mk.injEq, and_true, true_and]
  have low := minWordNat l e.minimum
  have adj := adjustedNat l (minWord l e.minimum) (cappedDelay c d m) (by rw [low]; omega)
  rw [low, delayNat, Nat.min_comm l.toNat e.minimum.toNat] at adj
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [low, Nat.min_comm]
    simp [Nat.mod_eq_of_lt (show min l.toNat e.minimum.toNat < 2 ^ 64 by have := l.isLt; omega)]
  · apply BitVec.eq_of_toNat_eq
    rw [weightedNatEight, adj]
    have sa := e.smoothed.isLt
    have la := l.isLt
    cases c <;> simp_all only [Bool.false_eq_true, if_false, if_true] <;>
      split <;> simp_all only [BitVec.toNat_ofNat] <;> apply Nat.mod_eq_of_lt <;> omega
  · apply BitVec.eq_of_toNat_eq
    rw [weightedNatFour, differenceNat, adj]
    have sa := e.smoothed.isLt
    have va := e.variance.isLt
    have la := l.isLt
    cases c <;> simp_all only [Bool.false_eq_true, if_false, if_true] <;>
      split <;> simp_all only [BitVec.toNat_ofNat] <;> apply Nat.mod_eq_of_lt <;> omega

end Quic.RTTSample
