import Proofs.QuicStreamDropRxUnlink

namespace Quic.StreamDropRx

open Quic.HeapAlloc Quic.HeapFree

structure ListEncoding (m : Bytes) (start k : Nat) (xs : List Nat) : Prop where
  head : readLE m (Quic.HeapAlloc.headField k) 8 = link xs.head?
  links : ∀ i q, xs[i]? = some q →
    readLE m (nextWord start q) 8 = link xs[i + 1]? ∧
      readLE m (prevWord start q) 8 = link (if i = 0 then none else xs[i - 1]?)

theorem erase_eq_at {xs : List Nat} {i z : Nat} (distinct : xs.Nodup) (found : xs[i]? = some z) :
    xs.erase z = xs.eraseIdx i := by
  induction xs generalizing i with
  | nil => simp at found
  | cons x xs ih =>
    cases i with
    | zero =>
      simp at found
      subst z
      simp
    | succ i =>
      have foundTail : xs[i]? = some z := found
      have mem := List.mem_of_getElem? foundTail
      have xNe : x ≠ z := fun eq => (List.nodup_cons.mp distinct).1 (eq.symm ▸ mem)
      have e : (x == z) = false := by simpa using xNe
      simp [e, ih (List.nodup_cons.mp distinct).2 foundTail]

theorem index_of_some {xs : List Nat} {i q : Nat} (found : xs[i]? = some q) :
    i < xs.length := by
  by_cases bound : i < xs.length
  · exact bound
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt bound)] at found
    cases found

theorem unequal_at_index {xs : List Nat} (distinct : xs.Nodup) {i j q : Nat}
    (current : xs[i]? = some q) (different : i ≠ j) : xs[j]? ≠ some q := by
  intro candidate
  exact different (List.getElem?_inj (index_of_some current)
    distinct (current.trans candidate.symm))

theorem encoding_erased {m m' : Bytes} {start k z : Nat} {xs : List Nat}
    (enc : ListEncoding m start k xs) (distinct : xs.Nodup) (member : z ∈ xs)
    (effects : OrderEffects m start k xs (neighbors xs z).1 (neighbors xs z).2 m') :
    ListEncoding m' start k (xs.erase z) := by
  obtain ⟨i, zi, neighborsEq⟩ := neighbors_index member
  have erase := erase_eq_at distinct zi
  rw [neighborsEq] at effects
  dsimp only at effects
  rw [erase]
  constructor
  · rw [effects.head, List.head?_eq_getElem?]
    by_cases zero : i = 0
    · subst i
      rw [List.getElem?_eraseIdx_of_ge (Nat.le_refl 0)]
      simp
    · rw [List.getElem?_eraseIdx_of_lt (Nat.pos_of_ne_zero zero), if_neg zero]
      have pred : (xs[i - 1]?).isNone = false := by
        have fit := index_of_some zi
        have old : i - 1 < xs.length := by omega
        rw [List.getElem?_eq_getElem old]
        rfl
      simpa only [pred, Bool.false_eq_true, if_false, List.head?_eq_getElem?] using enc.head
  · intro j q jq
    have oldMember := List.mem_of_mem_eraseIdx (List.mem_of_getElem? jq)
    rw [effects.next q oldMember, effects.previous q oldMember]
    by_cases before : j < i
    · have old : xs[j]? = some q := (List.getElem?_eraseIdx_of_lt before).symm.trans jq
      have oldLinks := enc.links j q old
      constructor
      · by_cases immediately : j + 1 = i
        · have nz : i ≠ 0 := by omega
          have pred : i - 1 = j := by omega
          rw [List.getElem?_eraseIdx_of_ge (show i ≤ j + 1 by omega),
            if_neg nz, pred, old, if_pos rfl]
          simp [immediately]
        · have earlier : j + 1 < i := by omega
          have nz : i ≠ 0 := by omega
          have neq : j ≠ i - 1 := by omega
          have different := unequal_at_index distinct old neq
          rw [List.getElem?_eraseIdx_of_lt earlier, if_neg nz, if_neg different]
          exact oldLinks.1
      · have different := unequal_at_index distinct old (show j ≠ i + 1 by omega)
        rw [if_neg different, oldLinks.2]
        by_cases zero : j = 0
        · simp [zero]
        · rw [if_neg zero, if_neg zero, List.getElem?_eraseIdx_of_lt (show j - 1 < i by omega)]
    · have ge : i ≤ j := Nat.le_of_not_gt before
      have old : xs[j + 1]? = some q := (List.getElem?_eraseIdx_of_ge ge).symm.trans jq
      have oldLinks := enc.links (j + 1) q old
      constructor
      · rw [List.getElem?_eraseIdx_of_ge (show i ≤ j + 1 by omega)]
        by_cases zero : i = 0
        · simpa [zero] using oldLinks.1
        · have different := unequal_at_index distinct old (show j + 1 ≠ i - 1 by omega)
          rw [if_neg zero, if_neg different]
          exact oldLinks.1
      · by_cases immediately : j = i
        · subst j
          rw [old, if_pos rfl]
          by_cases zero : i = 0
          · simp [zero]
          · rw [if_neg zero, if_neg zero, List.getElem?_eraseIdx_of_lt (show i - 1 < i by omega)]
        · have later : i < j := by omega
          have different := unequal_at_index distinct old (show j + 1 ≠ i + 1 by omega)
          have notzero : j ≠ 0 := by omega
          rw [if_neg different, oldLinks.2, if_neg (by omega : j + 1 ≠ 0), if_neg notzero,
            List.getElem?_eraseIdx_of_ge (show i ≤ j - 1 by omega)]
          rw [show j - 1 + 1 = j by omega, Nat.add_sub_cancel]

theorem heap_list_encoding {m : Bytes} {n : Nat} (h : Heap m n)
    {k : Nat} (valid : k < 64) : ListEncoding m h.start k (h.freeList k) :=
  ⟨h.heads k valid, h.links k⟩

end Quic.StreamDropRx
