import Proofs.QuicStreamCreditReference

namespace Quic.StreamCredit

def maxWord : Word := 0x3fffffffffffffff

def candidate (w : Word) (c : Credit) : Word :=
  let sum := c.consumed + w
  if sum ≤ maxWord then sum else maxWord

def threshold (w : Word) (c : Credit) : Prop :=
  c.advertised - c.consumed ≤ w >>> 1

instance (w : Word) (c : Credit) : Decidable (threshold w c) :=
  inferInstanceAs (Decidable (_ ≤ _))

theorem candidate_toNat (w : Word) (c : Credit) (hw : w.toNat < 2^60)
    (hc : validCredit c) :
    (candidate w c).toNat = min maxOffset (c.consumed.toNat + w.toNat) := by
  have capacity := hc.2
  have delivered := hc.1
  rw [maxOffset_value] at capacity
  have sum : (c.consumed + w).toNat = c.consumed.toNat + w.toNat :=
    BitVec.toNat_add_of_lt (by omega)
  have maxValue : maxWord.toNat = maxOffset := by decide
  unfold candidate
  simp only [BitVec.le_def, sum, maxValue]
  split <;> rename_i h
  · rw [sum, Nat.min_eq_right h]
  · rw [maxValue, Nat.min_eq_left (by omega)]

theorem threshold_iff (w : Word) (c : Credit) (hc : validCredit c) :
    threshold w c ↔
      2 * (c.advertised.toNat - c.consumed.toNat) ≤ w.toNat := by
  unfold threshold
  rw [BitVec.le_def, BitVec.toNat_sub_of_le (BitVec.le_def.mpr hc.1), BitVec.toNat_ushiftRight]
  change c.advertised.toNat - c.consumed.toNat ≤ w.toNat / 2 ↔ _
  omega

theorem replenish_eq (w flag : Word) (c : Credit) (hw : w.toNat < 2^60)
    (hc : validCredit c) :
    replenish w flag c =
      if threshold w c ∧ c.advertised < candidate w c then
        {c with advertised := candidate w c, flags := c.flags ||| flag}
      else c := by
  unfold replenish
  dsimp only
  have hgate : (threshold w c ∧ c.advertised < candidate w c) ↔
      (2 * (c.advertised.toNat - c.consumed.toNat) ≤ w.toNat ∧
        c.advertised.toNat < min maxOffset (c.consumed.toNat + w.toNat)) := by
    rw [threshold_iff _ _ hc, BitVec.lt_def, candidate_toNat _ _ hw hc]
  by_cases h : threshold w c ∧ c.advertised < candidate w c
  · rw [if_pos h, if_pos (hgate.mp h), ← candidate_toNat _ _ hw hc]
    simp
  · rw [if_neg h, if_neg (fun bad => h (hgate.mpr bad))]

end Quic.StreamCredit
