import Requirements.QuicCCAcked
import Std.Tactic

namespace Quic.CCAcked

/-- The quotient accumulated so far and the remainder in the original units. -/
def divideSteps (d : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, q, r => (q, r)
  | k + 1, q, r =>
    let place := 2 ^ k
    if d ≤ r / place then
      divideSteps d k (2 * q + 1) (r - d * place)
    else
      divideSteps d k (2 * q) r

theorem divideSteps_spec (d n k q r : Nat)
    (hn : n = d * 2 ^ k * q + r) (hr : r < d * 2 ^ k) :
    (divideSteps d k q r).1 = n / d ∧ (divideSteps d k q r).2 = n % d := by
  induction k generalizing q r with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one] at hn hr
    simp only [divideSteps]
    have hd : 0 < d := by omega
    have hdiv := Nat.div_add_mod n d
    have hmod := Nat.mod_lt n hd
    have hq : q = n / d := by
      rcases Nat.lt_trichotomy q (n / d) with h | h | h
      · have t := Nat.mul_le_mul_left d (show q + 1 ≤ n / d by omega)
        rw [Nat.mul_add, Nat.mul_one] at t
        omega
      · exact h
      · have t := Nat.mul_le_mul_left d (show n / d + 1 ≤ q by omega)
        rw [Nat.mul_add, Nat.mul_one] at t
        omega
    constructor
    · exact hq
    · rw [hq] at hn
      omega
  | succ k ih =>
    have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have scale : d * 2 ^ (k + 1) = 2 * (d * 2 ^ k) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      exact Nat.mul_comm _ _
    have hscale : d * 2 ^ (k + 1) * q = d * 2 ^ k * (2 * q) := by
      rw [scale, Nat.mul_comm 2, Nat.mul_assoc]
    rw [hscale] at hn
    rw [scale] at hr
    rw [divideSteps]
    split
    · rename_i h
      have hle := (Nat.le_div_iff_mul_le hp).mp h
      apply ih
      · rw [Nat.mul_add, Nat.mul_one]
        omega
      · omega
    · rename_i h
      apply ih
      · exact hn
      · exact (Nat.div_lt_iff_lt_mul hp).mp (by omega)

theorem divideWord_spec (numerator divisor : Word) (nonzero : divisor ≠ 0) :
    (divideSteps divisor.toNat 64 0 numerator.toNat).1 =
      numerator.toNat / divisor.toNat := by
  have hd : 0 < divisor.toNat := by
    by_cases hz : divisor.toNat = 0
    · exact False.elim (nonzero (BitVec.eq_of_toNat_eq (by simpa using hz)))
    · omega
  have hn := numerator.isLt
  exact (divideSteps_spec divisor.toNat numerator.toNat 64 0 numerator.toNat
    (by simp) (by exact Nat.lt_of_lt_of_le hn (Nat.le_mul_of_pos_left _ hd))).1


private theorem wordShiftGuard (d r : Word) (k : Nat) :
    d.toNat ≤ (r >>> k).toNat ↔ d.toNat * 2 ^ k ≤ r.toNat := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))

theorem shiftSubtract (d r : Word) (k : Nat) (h : d.toNat ≤ (r >>> k).toNat) :
    (r - (d <<< k)).toNat = r.toNat - d.toNat * 2 ^ k := by
  have hle := (wordShiftGuard d r k).mp h
  have hshift : (d <<< k).toNat = d.toNat * 2 ^ k := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle r.isLt)]
  rw [BitVec.toNat_sub_of_le, hshift]
  change (d <<< k).toNat ≤ r.toNat
  rwa [hshift]

def divideWords (d : Word) : Nat → Word → Word → Word
  | 0, q, _ => q
  | k + 1, q, r =>
    let doubled := q <<< (1 : Nat)
    if d.toNat ≤ (r >>> k).toNat then
      divideWords d k (doubled + 1) (r - (d <<< k))
    else
      divideWords d k doubled r

theorem divideWords_eq (d : Word) (k q : Nat) (r : Word) :
    divideWords d k (BitVec.ofNat 64 q) r =
      BitVec.ofNat 64 (divideSteps d.toNat k q r.toNat).1 := by
  induction k generalizing q r with
  | zero => rfl
  | succ k ih =>
    have shift := BitVec.shiftLeft_eq_mul_twoPow (BitVec.ofNat 64 q) 1
    have doubled : BitVec.ofNat 64 q <<< (1 : Nat) = BitVec.ofNat 64 (2 * q) := by
      rw [shift, Nat.mul_comm, BitVec.ofNat_mul]
      rfl
    have doubledPlus : (BitVec.ofNat 64 q <<< (1 : Nat)) + 1 = BitVec.ofNat 64 (2 * q + 1) := by
      rw [doubled, BitVec.ofNat_add]
      rfl
    have guard : d.toNat ≤ (r >>> k).toNat ↔ d.toNat ≤ r.toNat / 2 ^ k := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    by_cases h : d.toNat ≤ (r >>> k).toNat
    · simp only [divideWords, divideSteps, if_pos h, if_pos (guard.mp h), doubledPlus]
      rw [ih, shiftSubtract d r k h]
    · simp only [divideWords, divideSteps, if_neg h, if_neg (fun h' => h (guard.mpr h')), doubled]
      exact ih _ _

theorem machineQuotient (n d : Word) (nonzero : d ≠ 0) :
    divideWords d 64 0 n = BitVec.ofNat 64 (n.toNat / d.toNat) := by
  change divideWords d 64 (BitVec.ofNat 64 0) n = _
  rw [divideWords_eq, divideWord_spec n d nonzero]

theorem divisionSites_bound (common subtract loop : List Nat) (d : Word) (k : Nat) (r : Word) :
    (divisionSites common subtract loop d k r).length ≤
      (common.length + subtract.length + loop.length) * k := by
  induction k generalizing r with
  | zero => simp [divisionSites]
  | succ k ih =>
    rw [Nat.mul_succ, divisionSites]
    split
    · simp only [List.length_append]
      have hr := ih (r - (d <<< k))
      omega
    · simp only [List.length_append]
      have hr := ih r
      omega


theorem noReaction (s : CongestionState) (sent size : Word)
    (epoch : ¬ outsideRecovery s sent) :
    transition s sent size = ⟨0, s⟩ ∧ updatesWindow s sent size = false := by
  have time : sent.toNat ≤ s.recovery.toNat := Nat.le_of_not_gt epoch
  simp [transition, updatesWindow, time]

theorem invalidPrep (s : CongestionState) (sent size : Word)
    (epoch : outsideRecovery s sent) (avoid : avoidance s)
    (overflow : s.window = 0 ∨ limit ≤ datagramSize * size.toNat) :
    transition s sent size = ⟨invalidArgument, s⟩ ∧ updatesWindow s sent size = false := by
  have time : ¬ sent.toNat ≤ s.recovery.toNat := Nat.not_le_of_gt epoch
  have avoid' : s.threshold.toNat ≤ s.window.toNat := avoid
  have h : transition s sent size = ⟨invalidArgument, s⟩ := by
    simp only [transition, if_neg time, if_pos (And.intro avoid' overflow)]
  exact ⟨h, by simp [updatesWindow, h, invalidArgument]⟩

theorem afterChecks (s : CongestionState) (sent size growth : Word)
    (epoch : outsideRecovery s sent)
    (arith : ¬ (avoidance s ∧ (s.window = 0 ∨ limit ≤ datagramSize * size.toNat)))
    (needed : growth.toNat =
      (if avoidance s then datagramSize * size.toNat / s.window.toNat else size.toNat)) :
    let fits := s.window.toNat + growth.toNat < limit
    transition s sent size = (if fits then ⟨0, {s with window := s.window + growth}⟩
      else ⟨invalidArgument, s⟩) ∧ updatesWindow s sent size = decide fits := by
  have time : ¬ sent.toNat ≤ s.recovery.toNat := Nat.not_le_of_gt epoch
  have time' : s.recovery.toNat < sent.toNat := epoch
  have arith' : ¬ (s.threshold.toNat ≤ s.window.toNat ∧
      (s.window = 0 ∨ limit ≤ datagramSize * size.toNat)) := arith
  have needed' : growth.toNat =
      (if s.threshold.toNat ≤ s.window.toNat then datagramSize * size.toNat / s.window.toNat
        else size.toNat) := needed
  have add : BitVec.ofNat 64 (s.window.toNat + growth.toNat) = s.window + growth := by
    rw [BitVec.ofNat_add]
    simp
  simp only [transition, time, arith', if_false, ← needed', add, updatesWindow, time',
    decide_true, Bool.true_and]
  by_cases fits : s.window.toNat + growth.toNat < limit
  · simp [fits]
  · simp [fits, invalidArgument]

theorem machineQuotient_toNat (d size : Word) (nonzero : d ≠ 0)
    (bound : datagramSize * size.toNat < limit) :
    (divideWords d 64 0 (BitVec.ofNat 64 (datagramSize * size.toNat))).toNat =
      datagramSize * size.toNat / d.toNat := by
  rw [machineQuotient _ _ nonzero]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show datagramSize * size.toNat < 2 ^ 64 from bound)]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) bound)

end Quic.CCAcked
