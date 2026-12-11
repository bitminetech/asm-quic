import Expected.QuicCloseTimerArithmetic

namespace Quic.CloseTimer

private theorem checkedAdd_spec (a b : Word) :
    checkedAdd a b =
      if a.toNat + b.toNat < 2^64 then some (a + b) else none := by
  simp only [checkedAdd]
  have ha := a.isLt
  have hb := b.isLt
  rw [BitVec.toNat_add]
  split <;> split <;> first | rfl | omega

private theorem addNat (a b : Word) (fits : a.toNat + b.toNat < 2^64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt fits]

private theorem checkedClamp (now p : Word) :
    checkedDeadline now (some p) =
      BitVec.ofNat 64 (min lastFinite (now.toNat + 3 * p.toNat)) := by
  have small (sum : Word) (h : sum.toNat = now.toNat + 3 * p.toNat) :
      (if sum = -1 then BitVec.ofNat 64 lastFinite else sum) =
        BitVec.ofNat 64 (min lastFinite (now.toNat + 3 * p.toNat)) := by
    rw [← h]
    have bound := sum.isLt
    have hn : (-1 : Word).toNat = 2^64 - 1 := by decide
    unfold lastFinite
    split
    next hs =>
      rw [hs, hn]
      rfl
    next hs =>
      have hn' : sum.toNat ≠ 2^64 - 1 := fun eq =>
        hs (BitVec.eq_of_toNat_eq (eq.trans hn.symm))
      rw [Nat.min_eq_right (by omega)]
      simp
  by_cases first : now.toNat + p.toNat < 2^64
  · have value1 := addNat now p first
    by_cases second : (now + p).toNat + p.toNat < 2^64
    · have value2 := addNat (now + p) p second
      by_cases third : (now + p + p).toNat + p.toNat < 2^64
      · have value3 := addNat (now + p + p) p third
        simpa only [checkedDeadline, bind, Option.bind_some, checkedAdd_spec, if_pos first, if_pos second, if_pos third] using
          small (now + p + p + p) (by rw [value3, value2, value1]; omega)
      · rw [Nat.min_eq_left (by unfold lastFinite; omega)]
        simp only [checkedDeadline, bind, Option.bind_some, checkedAdd_spec, if_pos first, if_pos second, if_neg third]
    · rw [Nat.min_eq_left (by unfold lastFinite; omega)]
      simp only [checkedDeadline, bind, Option.bind_some, Option.bind_none, checkedAdd_spec, if_pos first, if_neg second]
  · rw [Nat.min_eq_left (by unfold lastFinite; omega)]
    simp only [checkedDeadline, bind, Option.bind_some, Option.bind_none, checkedAdd_spec, if_neg first]

/-- Resetting the PTO counter makes the historical and uncapped periods coincide. -/
theorem period_zero (space smooth variance maxDelay : Word) :
    PTOPeriodUncapped.period space smooth variance maxDelay 0 =
      PTOPeriod.period space smooth variance maxDelay 0 := rfl

theorem arithmetic_equal : ArithmeticExpected := by
  intro now smooth variance maxDelay
  rw [period_zero]
  unfold deadline PTOPeriod.period
  dsimp only
  split
  next admitted =>
    rw [checkedClamp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt admitted.2]
  next refused =>
    have space : (2 : Word).toNat ≤ 2 := by decide
    have overflow : 2^64 ≤ PTOPeriod.duration 2 smooth variance maxDelay 0 := by omega
    change BitVec.ofNat 64 lastFinite = _
    rw [Nat.min_eq_left (by unfold lastFinite; omega)]

end Quic.CloseTimer
