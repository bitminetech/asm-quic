import Reference.QuicSetLossTimer

namespace Quic.SetLossTimer

theorem deadline_lt_unset (origin : Word) (period : Nat) :
    (deadline origin period).toNat < unset.toNat := by
  have bound := Nat.min_le_right (origin.toNat + period) latest.toNat
  have lm : latest.toNat = 18446744073709551614 := by decide
  have um : unset.toNat = 18446744073709551615 := by decide
  simp only [deadline, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem deadline_checked (origin period : Word) :
    deadline origin period.toNat =
      if (origin + period).toNat < period.toNat ∨ origin + period = unset then latest
      else origin + period := by
  unfold deadline
  have ho := origin.isLt
  have hp := period.isLt
  have lm : latest.toNat = 18446744073709551614 := by decide
  have um : unset.toNat = 18446744073709551615 := by decide
  rw [lm]
  by_cases fits : origin.toNat + period.toNat < 2 ^ 64
  · have sum : (origin + period).toNat = origin.toNat + period.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt fits]
    have nocarry : ¬(origin + period).toNat < period.toNat := by omega
    simp only [nocarry, false_or]
    by_cases sentinel : origin + period = unset
    · rw [if_pos sentinel]
      have eq := congrArg BitVec.toNat sentinel
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt fits, um] at eq
      rw [Nat.min_eq_right (by omega)]
      rfl
    · rw [if_neg sentinel, Nat.min_eq_left]
      · apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, sum]
      · have ne : origin.toNat + period.toNat ≠ 18446744073709551615 := by
          intro eq
          apply sentinel
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt fits, eq, um]
        omega
  · have sum : (origin + period).toNat = origin.toNat + period.toNat - 2 ^ 64 := by
      rw [BitVec.toNat_add, Nat.mod_eq_sub_mod (by omega : 2 ^ 64 ≤ origin.toNat + period.toNat)]
      exact Nat.mod_eq_of_lt (by omega)
    have carry : (origin + period).toNat < period.toNat := by omega
    rw [if_pos (Or.inl carry), Nat.min_eq_right (by omega)]
    rfl

theorem deadline_period (r : Recovery) (space : Space) (origin : Word) :
    probeDeadline r space origin = deadline origin
      ((Quic.PTOPeriod.period space.id r.smooth r.variance r.delay r.backoff).2.getD unset).toNat := by
  have valid : space.id.toNat ≤ 2 := by cases space <;> decide
  unfold probeDeadline Quic.PTOPeriod.period
  simp only [valid, true_and]
  split
  · rename_i fits
    simp only [Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  · rename_i over
    have lm : latest.toNat = 18446744073709551614 := by decide
    have um : unset.toNat = 18446744073709551615 := by decide
    unfold deadline
    rw [Option.getD_none, lm, um, Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]

end Quic.SetLossTimer
