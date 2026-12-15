import Proofs.QuicStreamAckedSplit

namespace Quic.StreamAcked
open Quic.RangesAdd
open Quic.StreamAcknowledged

variable {xs : List Interval} {r : Interval} {f : BitVec 64}

theorem full_contiguous (canon : Canonical f xs) (valid : r.start ≤ r.stop)
    (full : (plan xs ⟨r,6⟩).1 = 1) (touch : r.start ≤ f) :
    acknowledge f xs r = ⟨if f ≤ r.stop then r.stop else f,xs,[]⟩ := by
  obtain ⟨front,rest,h,len,early,late,eq⟩ :=
    full_decomposition canon.1 valid canon.2.1 full
  have empty : front = [] := by
    cases front with
    | nil => rfl
    | cons x tail =>
      have hx : x ∈ xs := by rw [h];simp
      have le := canon.1.1 x hx
      have above := canon.2.2 x hx
      have lt := early x (by simp)
      bv_omega
  subst front
  simp only [List.nil_append] at h eq
  subst rest
  let next := if f ≤ r.stop then r.stop else f
  have after : ∀ x ∈ xs, next < x.start := by
    intro x hx
    dsimp only [next]
    split
    · exact late x hx
    · exact canon.2.2 x hx
  unfold acknowledge
  dsimp only
  rw [eq,drain,if_pos touch,stopped after]
  simp [next,List.take_of_length_le canon.2.1,List.drop_eq_nil_of_le canon.2.1]

theorem replace_last (first middle : List Interval) (last : Interval)
    (valid : r.start ≤ r.stop)
    (wf : wellFormed (first ++ (middle ++ [last])))
    (early : ∀ x ∈ first, x.stop < r.start)
    (later : ∀ x ∈ middle ++ [last], r.stop < x.start) :
    (exactSplice (first ++ middle) r).apply (first ++ middle) = first ++ r :: middle := by
  have gap : ∀ x, middle.head? = some x → ¬ x.stop < r.start ∧ r.stop < x.start := by
    intro x head
    have mem : x ∈ middle := List.mem_of_mem_head? head
    have validX := wf.1 x (by simp [mem])
    have after := later x (by simp [mem])
    exact ⟨by bv_omega,after⟩
  rw [exactSplice_gap first middle r early gap]
  simp [Splice.apply]

theorem overflow_gap (canon : Canonical f xs) (valid : r.start ≤ r.stop)
    (full : (plan xs ⟨r,6⟩).1 = 1) (gap : f < r.start) :
    ∃ pre last, xs = pre ++ [last] ∧ pre.length = 5 ∧
      let before := r.start < last.start
      let keep := if before then (exactSplice pre r).apply pre else xs
      let retry := if before then last else r
      acknowledge f xs r = ⟨f,keep,[retry]⟩ ∧ Canonical f keep ∧
      f < retry.start ∧ retry.start ≤ retry.stop := by
  obtain ⟨front,rest,h,len,early,late,eq⟩ :=
    full_decomposition canon.1 valid canon.2.1 full
  have ordered := exactSplice_ordered xs r canon.1 valid
  rw [eq] at ordered
  have allAbove : ∀ x ∈ front ++ r :: rest, f < x.start := by
    intro x hx
    simp only [List.mem_append,List.mem_cons] at hx
    rcases hx with a | b | c
    · exact canon.2.2 x (by rw [h];simp [a])
    · exact b.symm ▸ gap
    · exact canon.2.2 x (by rw [h];simp [c])
  unfold acknowledge
  dsimp only
  rw [eq,stopped allAbove]
  by_cases empty : rest = []
  · subst rest
    simp only [List.append_nil] at h
    subst front
    obtain ⟨pre,last,p,n⟩ := split_six xs len
    have mem : last ∈ xs := by rw [p];simp
    have v := canon.1.1 last mem
    have e := early last mem
    have no : ¬ r.start < last.start := by bv_omega
    refine ⟨pre,last,p,n,?_⟩
    rw [← len,List.take_left,List.drop_left]
    simp [no,canon,gap,valid]
  · have splitLast : ∃ middle last, rest = middle ++ [last] := by
      have pos : 0 < rest.length := List.length_pos_iff.mpr empty
      have one : (rest.drop (rest.length - 1)).length = 1 := by rw [List.length_drop];omega
      obtain ⟨last,eq⟩ := List.length_eq_one_iff.mp one
      exact ⟨rest.take (rest.length - 1),last,by rw [← eq,List.take_append_drop]⟩
    obtain ⟨middle,last,rfl⟩ := splitLast
    have old := canon.1
    rw [h] at old
    have lt := late last (by simp)
    have before : r.start < last.start := by bv_omega
    have n : (front ++ middle).length = 5 := by
      rw [h] at len
      simp at len ⊢
      omega
    have n' : (front ++ r :: middle).length = 6 := by simp at n ⊢;omega
    have next := replace_last front middle last valid old early late
    have v := old.1 last (by simp)
    have high := canon.2.2 last (by rw [h];simp)
    refine ⟨front ++ middle,last,by rw [h,List.append_assoc],n,?_⟩
    simp only [before,if_true,next]
    have join : front ++ r :: (middle ++ [last]) = (front ++ r :: middle) ++ [last] := by simp
    rw [join] at ordered allAbove ⊢
    have sub := List.prefix_append (front ++ r :: middle) [last]
    have kept : Canonical f (front ++ r :: middle) :=
      ⟨⟨fun x hx => ordered.1 x (sub.subset hx),ordered.2.sublist sub.sublist⟩,
        Nat.le_of_eq n',fun x hx => allAbove x (sub.subset hx)⟩
    rw [← n',List.take_left,List.drop_left]
    exact ⟨rfl,kept,high,v⟩

end Quic.StreamAcked
