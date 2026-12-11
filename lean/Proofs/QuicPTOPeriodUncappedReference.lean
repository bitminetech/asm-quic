import Expected.QuicPTOPeriodUncappedReference

namespace Quic.PTOPeriodUncapped

private theorem shiftFits (x : Word) (n : Nat) :
    (x <<< n) >>> n = x ↔ x.toNat * 2^n < 2^64 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  constructor
  · intro h
    apply Classical.byContradiction
    intro over
    have over : 2^64 ≤ x.toNat * 2^n := by omega
    have hs : (x.toNat * 2^n) % 2^64 < x.toNat * 2^n :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) over
    have he := Nat.div_mul_le_self ((x.toNat * 2^n) % 2^64) (2^n)
    rw [h] at he
    omega
  · intro h
    rw [Nat.mod_eq_of_lt h, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]

private theorem addFits (a b : Word) :
    ¬ (a + b).toNat < a.toNat ↔ a.toNat + b.toNat < 2^64 := by
  have ha := a.isLt
  have hb := b.isLt
  rw [BitVec.toNat_add]
  by_cases h : a.toNat + b.toNat < 2^64
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have hmod : (a.toNat + b.toNat) % 2^64 = a.toNat + b.toNat - 2^64 := by omega
    rw [hmod]
    omega

private theorem varianceFits (v : Word) : v >>> (62 : Nat) = 0 ↔ 4 * v.toNat < 2^64 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change v.toNat / 2^62 = 0 ↔ _
  omega

theorem checkedPeriod_eq (w : PublicWords) : checkedPeriod w = result w := by
  unfold checkedPeriod result period duration
  by_cases valid : w.space.toNat ≤ 2
  case neg => simp [valid, show 2 < w.space.toNat by omega]
  simp only [show ¬ 2 < w.space.toNat by omega, false_or, valid, true_and]
  let q : Nat := max (4 * w.variance.toNat) granularity
  let d : Word := if w.space = 2 then w.delay else 0
  let n : Nat := backoff w.count
  have hp : 0 < 2^n := Nat.pow_pos (by decide)
  have hl : ∀ x : Nat, x ≤ x * 2^n := by
    intro x
    simpa using Nat.mul_le_mul_left x (show 1 ≤ 2^n by omega)
  have hd : d.toNat = (if w.space = 2 then w.delay.toNat else 0) := by
    unfold d
    split <;> rfl
  rw [← hd]
  change _ = if (w.smooth.toNat + q + d.toNat) * 2^n < 2^64 then
    (0, some (BitVec.ofNat 64 ((w.smooth.toNat + q + d.toNat) * 2^n))) else (2, none)
  by_cases hv : w.variance >>> (62 : Nat) = 0
  · simp only [hv, ne_eq, not_true, if_false]
    have hvm := (varianceFits w.variance).mp hv
    have hbase : (basePeriod w.variance).toNat = q := by
      unfold basePeriod q
      have hm : (w.variance <<< (2 : Nat)).toNat = 4 * w.variance.toNat := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
        omega
      dsimp only
      rw [hm]
      unfold granularity
      split
      · change 1000 = _
        omega
      · rw [hm]
        omega
    by_cases hs : (basePeriod w.variance).toNat + w.smooth.toNat < 2^64
    · have hs' := (addFits _ _).mpr hs
      simp only [hs', false_or]
      have hsm : (basePeriod w.variance + w.smooth).toNat = w.smooth.toNat + q := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt hs, hbase, Nat.add_comm]
      change (if (basePeriod w.variance + w.smooth + d).toNat <
              (basePeriod w.variance + w.smooth).toNat ∨
              64 ≤ n ∨ ((basePeriod w.variance + w.smooth + d) <<< n) >>> n ≠
                basePeriod w.variance + w.smooth + d then _ else _) = _
      by_cases ha : (basePeriod w.variance + w.smooth).toNat + d.toNat < 2^64
      · have ha' := (addFits _ _).mpr ha
        simp only [ha', false_or, ne_eq, shiftFits]
        have hsum : (basePeriod w.variance + w.smooth + d).toNat =
          w.smooth.toNat + q + d.toNat := by
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt ha, hsm]
        rw [hsum]
        by_cases count : 64 ≤ n
        · have pow : 2^64 ≤ 2^n := Nat.pow_le_pow_right (by decide) count
          have positive : 1 ≤ w.smooth.toNat + q + d.toNat := by
            unfold q granularity
            omega
          have overflow : ¬ (w.smooth.toNat + q + d.toNat) * 2^n < 2^64 := by
            have hm := Nat.mul_le_mul_right (2^n) positive
            simp only [Nat.one_mul] at hm
            omega
          rw [if_pos (Or.inl count), if_neg overflow]
        simp only [count, false_or]
        by_cases fit : (w.smooth.toNat + q + d.toNat) * 2^n < 2^64
        · rw [if_neg (not_not_intro fit), if_pos fit]
          congr 2
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, hsum]
        · rw [if_pos fit, if_neg fit]
      · have ha' : (basePeriod w.variance + w.smooth + d).toNat <
          (basePeriod w.variance + w.smooth).toNat := by
          apply Classical.byContradiction
          intro alt
          exact ha ((addFits _ _).mp (by omega))
        rw [hsm] at ha
        rw [if_pos (Or.inl ha'), if_neg (by have := hl (w.smooth.toNat + q + d.toNat); omega)]
    · have hs' : (basePeriod w.variance + w.smooth).toNat < (basePeriod w.variance).toNat := by
        apply Classical.byContradiction
        intro alt
        exact hs ((addFits _ _).mp (by omega))
      rw [hbase] at hs
      rw [if_pos (Or.inl hs'), if_neg (by have := hl (w.smooth.toNat + q + d.toNat); omega)]
  · rw [if_pos hv, if_neg]
    have hn : ¬ 4 * w.variance.toNat < 2^64 := fun h => hv ((varianceFits _).mpr h)
    have hq : 4 * w.variance.toNat ≤ q := Nat.le_max_left _ _
    have := hl (w.smooth.toNat + q + d.toNat)
    omega

theorem arithmetic_equal : ExpectedArithmetic := checkedPeriod_eq

#print axioms arithmetic_equal

end Quic.PTOPeriodUncapped
