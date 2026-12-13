import Proofs.QuicCrxCompactReference

namespace Quic.CrxCompact

open Quic.Reference.CrxCompact

theorem nonzeroStateValid {s : Quic.Reference.CrxCompact.State}
    (success : status s = 0) (positive : 0 < s.taken) :
    ∃ first tail, s.ranges = first :: tail ∧ first.start = 0 ∧ s.taken ≤ first.stop ∧
      s.taken ≤ endOf s.ranges ∧ endOf s.ranges ≤ capacity ∧
      s.base + endOf s.ranges ≤ maxCryptoOffset := by
  have good : valid s = true ∧ endOf s.ranges ≤ capacity := by
    by_cases valid : valid s = true
    · refine ⟨valid, Nat.le_of_not_gt ?_⟩
      intro over
      simp [status, valid, over] at success
    · have bad := Bool.eq_false_iff.mpr valid
      simp [status, bad] at success
  have shape := good.1
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at shape
  generalize ranges : s.ranges = rs at *
  have minEnd (a : Range) (tail : List Range)
      (ordered : separated (a::tail) = true)
      (widths : tail.all (fun r => decide (r.start < r.stop)) = true) :
      a.stop ≤ endOf (a::tail) := by
    induction tail generalizing a with
    | nil => exact Nat.le_refl _
    | cons b tail ih =>
      simp only [separated, Bool.and_eq_true, decide_eq_true_eq, List.all_cons] at ordered widths
      have h := ih b ordered.2 widths.2
      change a.stop ≤ endOf (b :: tail)
      omega
  cases rs with
  | nil => simp [contiguousPrefix, ranges, Nat.ne_of_gt positive] at shape
  | cons first tail =>
    have firstFacts : first.start = 0 ∧ s.taken ≤ first.stop := by
      simpa [contiguousPrefix, ranges, Nat.ne_of_gt positive] using shape.1.2
    have widths := shape.1.1.1.2
    rw [List.all_cons, Bool.and_eq_true] at widths
    exact ⟨first, tail, rfl, firstFacts.1, firstFacts.2, Nat.le_trans firstFacts.2 (minEnd first tail shape.1.1.2 widths.2),
      good.2, shape.2⟩

end Quic.CrxCompact
