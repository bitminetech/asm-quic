import Expected.QuicPersistentCongestionReference

namespace Quic.PersistentCongestion

def carry (a b : Word) : Prop := 2^64 ≤ a.toNat + b.toNat

instance (a b : Word) : Decidable (carry a b) :=
  inferInstanceAs (Decidable (2^64 ≤ a.toNat + b.toNat))

def exceedsChecked (span smooth variance delay : Word) : Bool :=
  if variance >>> 62 = 0 then
    let scaled := variance <<< 2
    let jitter := if 1000 ≤ scaled.toNat then scaled else 1000
    if carry jitter smooth then false else
      let partialSum := jitter + smooth
      if carry partialSum delay then false else
        let sum := partialSum + delay
        if carry sum sum then false else
          let twice := sum + sum
          if carry twice sum then false else decide ((twice + sum).toNat < span.toNat)
  else false

theorem carry_iff_wrapped_lt (a b : Word) : carry a b ↔ (a + b).toNat < a.toNat := by
  unfold carry
  rw [BitVec.toNat_add]
  have aBound := a.isLt
  have bBound := b.isLt
  omega

private theorem toNat_add_checked {x y : Word} (h : ¬ carry x y) :
    (x + y).toNat = x.toNat + y.toNat :=
  BitVec.toNat_add_of_lt (Nat.lt_of_not_ge h)

theorem arithmetic : ArithmeticExpected exceedsChecked := by
  intro span state
  have spanBound := span.isLt
  have high : state.variance >>> 62 = 0 ↔ state.variance.toNat < 2^62 := by
    rw [BitVec.toNat_eq, BitVec.toNat_ushiftRight]
    rw [Nat.shiftRight_eq_div_pow]
    change state.variance.toNat / 2^62 = 0 ↔ _
    omega
  unfold exceedsChecked
  by_cases varianceBound : state.variance.toNat < 2^62
  · rw [if_pos (high.mpr varianceBound)]
    let scaled := state.variance <<< 2
    let jitter := if 1000 ≤ scaled.toNat then scaled else (1000 : Word)
    have scaledNat : scaled.toNat = 4 * state.variance.toNat := by
      rw [BitVec.toNat_shiftLeft]
      rw [Nat.shiftLeft_eq]
      change state.variance.toNat * 4 % 2^64 = _
      exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
    have jitterNat : jitter.toNat = max (4 * state.variance.toNat) 1000 := by
      unfold jitter
      split
      · rename_i large
        rw [scaledNat] at large
        rw [scaledNat, Nat.max_eq_left large]
      · rename_i small
        rw [scaledNat] at small
        rw [Nat.max_eq_right (by omega)]
        rfl
    change (if carry jitter state.smoothedRTT then _ else _) = _
    unfold RecoveryState.duration
    rw [← jitterNat]
    by_cases c1 : carry jitter state.smoothedRTT
    · rw [if_pos c1]
      unfold carry at c1
      symm
      apply decide_eq_false
      omega
    · rw [if_neg c1]
      try dsimp only
      let partialSum := jitter + state.smoothedRTT
      change (if carry partialSum state.maxAckDelay then _ else _) = _
      by_cases c2 : carry partialSum state.maxAckDelay
      · rw [if_pos c2]
        unfold carry at c2
        change 2^64 ≤ (jitter + state.smoothedRTT).toNat + state.maxAckDelay.toNat at c2
        rw [toNat_add_checked c1] at c2
        symm
        apply decide_eq_false
        omega
      · rw [if_neg c2]
        try dsimp only
        let sum := partialSum + state.maxAckDelay
        have sumNat : sum.toNat = jitter.toNat + state.smoothedRTT.toNat + state.maxAckDelay.toNat := by
          change (partialSum + state.maxAckDelay).toNat = _
          rw [toNat_add_checked c2]
          change (jitter + state.smoothedRTT).toNat + state.maxAckDelay.toNat = _
          rw [toNat_add_checked c1]
        change (if carry sum sum then _ else _) = _
        by_cases c3 : carry sum sum
        · rw [if_pos c3]
          unfold carry at c3
          rw [sumNat] at c3
          symm
          apply decide_eq_false
          omega
        · rw [if_neg c3]
          try dsimp only
          change (if carry (sum + sum) sum then _ else _) = _
          by_cases c4 : carry (sum + sum) sum
          · rw [if_pos c4]
            unfold carry at c4
            rw [toNat_add_checked c3, sumNat] at c4
            symm
            apply decide_eq_false
            omega
          · rw [if_neg c4]
            change decide (((sum + sum) + sum).toNat < span.toNat) = _
            rw [toNat_add_checked c4, toNat_add_checked c3, sumNat]
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_eq]
            omega
  · rw [if_neg (fun h => varianceBound (high.mp h))]
    symm
    apply decide_eq_false
    unfold RecoveryState.duration
    have lower := Nat.le_max_left (4 * state.variance.toNat) 1000
    omega

end Quic.PersistentCongestion
