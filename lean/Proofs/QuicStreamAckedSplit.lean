import Reference.QuicStreamAcked
import Proofs.QuicRangesAddOrder

namespace Quic.StreamAcked

open Quic.RangesAdd
open Quic.StreamAcknowledged

variable {xs : List Interval} {r : Interval} {f : BitVec 64}

theorem full_decomposition (wf : wellFormed xs) (valid : r.start ≤ r.stop)
    (size : xs.length ≤ 6) (overflow : (plan xs ⟨r,6⟩).1 = 1) :
    ∃ front rest, xs = front ++ rest ∧ xs.length = 6 ∧
      (∀ x ∈ front, x.stop < r.start) ∧ (∀ x ∈ rest, r.stop < x.start) ∧
      (exactSplice xs r).apply xs = front ++ r :: rest := by
  have h : ¬ r.stop < r.start := by bv_omega
  unfold plan at overflow
  dsimp only at overflow
  split at overflow
  · simp_all
  split at overflow
  · simp at overflow
  next no =>
    obtain ⟨front,middle,rest,eq,op,early,_,_,late⟩ := exactSplice_window xs r wf
    rw [op] at no
    dsimp only at no
    have empty : middle = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst middle
    simp only [List.append_nil,List.length_nil,Nat.add_zero,List.foldl_nil] at eq op late
    refine ⟨front,rest,eq,by omega,early,late,?_⟩
    rw [op,eq]
    simp [Splice.apply]

theorem stopped (above : ∀ x ∈ xs, f < x.start) :
    drain f xs = (f,xs) := by
  cases xs with
  | nil => rfl
  | cons x tail =>
    have lt := above x (by simp)
    rw [drain,if_neg (by bv_omega)]

theorem split_six (xs : List Interval) (size : xs.length = 6) :
    ∃ pre last, xs = pre ++ [last] ∧ pre.length = 5 := by
  have one : (xs.drop 5).length = 1 := by simp [size]
  obtain ⟨last,h⟩ := List.length_eq_one_iff.mp one
  refine ⟨xs.take 5,last,?_,by simp [size]⟩
  rw [← h,List.take_append_drop]

theorem fit {f : BitVec 64} (size : xs.length ≤ 6) :
    let next := drain f xs
    next.2.length ≤ 6 := by
  induction xs generalizing f with
  | nil => simp [drain]
  | cons x xs ih =>
    dsimp only
    rw [drain]
    split
    · exact ih (by simp at size;omega)
    · exact size

theorem drain_small (f : BitVec 64) (xs : List Interval) (size : xs.length ≤ 6) :
    (drain f xs).2.take 6 = (drain f xs).2 ∧ (drain f xs).2.drop 6 = [] :=
  ⟨List.take_of_length_le (fit (f := f) size), List.drop_eq_nil_of_le (fit (f := f) size)⟩

theorem accepted (wf : wellFormed xs) (valid : r.start ≤ r.stop)
    (size : xs.length ≤ 6) (ok : (plan xs ⟨r,6⟩).1 ≠ 1) :
    let op := exactSplice xs r
    plan xs ⟨r,6⟩ = (0,some op) ∧ (op.apply xs).length ≤ 6 ∧ wellFormed (op.apply xs) := by
  dsimp only
  have h : ¬ r.stop < r.start := by bv_omega
  have bounds := exactSplice_bounds xs r
  have count := splice_count _ _ bounds.1 bounds.2
  have bad : ¬ (6 ≠ (4 : Nat) ∧ 6 ≠ (6 : Nat) ∨ 6 < xs.length ∨ r.stop < r.start) := by
    simp [h,Nat.not_lt.mpr size]
  unfold plan at ok ⊢
  dsimp only at ok ⊢
  rw [if_neg bad] at ok ⊢
  split
  next => exact ⟨rfl,by omega,exactSplice_ordered xs r wf valid⟩
  next no => simp [no] at ok

end Quic.StreamAcked
