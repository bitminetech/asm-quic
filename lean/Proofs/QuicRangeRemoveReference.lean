import Expected.QuicRangeRemoveContract

namespace Quic.RangeRemove

theorem sourceSlot_mono {count index i j : Nat} (ordered : i < j) (active : j < nextCount count index) :
    sourceSlot count index i < sourceSlot count index j := by
  unfold sourceSlot
  split
  · rename_i a
    split
    · omega
    · rename_i b
      obtain ⟨ok, lower, upper⟩ := a
      have bound : j < count - 1 := by simpa [nextCount, ok] using active
      exact False.elim (b ⟨ok, by omega, by omega⟩)
  · split <;> omega

theorem sourceSlot_active {count index slot : Nat}
    (active : slot < nextCount count index) : sourceSlot count index slot < count := by
  unfold nextCount at active
  unfold sourceSlot
  split at active <;> split <;> omega

theorem sourceSlot_capacity {count index slot : Nat}
    (validCount : count ≤ capacity) (active : slot < nextCount count index) :
    sourceSlot count index slot < capacity :=
  Nat.lt_of_lt_of_le (sourceSlot_active active) validCount

theorem copy_bounds {space count cursor : Nat}
    (validCount : count ≤ capacity)
    (remaining : cursor + 1 < count) :
    cursor < 11 ∧
    space + 80 ≤ slotAddress space cursor ∧
    slotAddress space (cursor + 1) + 16 ≤ space + 272 ∧
    slotAddress space cursor + 16 = slotAddress space (cursor + 1) := by
  unfold capacity at validCount
  simp only [slotAddress]
  omega

theorem copy_preserves_shift {old now : ByteMemory} {space index cursor : Nat}
    (shift : shiftedPrefix old now space index cursor) (before : index ≤ cursor) :
    shiftedPrefix old (copySlot now space cursor) space index (cursor + 1) := by
  intro address
  have h := shift address
  have h' := shift (address + 16)
  unfold copySlot
  by_cases w : slotAddress space cursor ≤ address ∧ address < slotAddress space (cursor + 1)
  · rw [if_pos w]
    have out : ¬ (slotAddress space index ≤ address + 16 ∧ address + 16 < slotAddress space cursor) := by
      omega
    rw [h', if_neg out]
    exact (if_pos ⟨by unfold slotAddress at *; omega, w.2⟩).symm
  · rw [if_neg w, h]
    have equivalent : (slotAddress space index ≤ address ∧ address < slotAddress space cursor) ↔
        (slotAddress space index ≤ address ∧ address < slotAddress space (cursor + 1)) := by
      unfold slotAddress at *
      omega
    simp only [equivalent]

theorem copySlots_correct (old now : ByteMemory) (space index cursor fuel : Nat)
    (shift : shiftedPrefix old now space index cursor) (before : index ≤ cursor) :
    shiftedPrefix old (copySlots space cursor now fuel) space index (cursor + fuel) := by
  induction fuel generalizing cursor now with
  | zero => simpa [copySlots] using shift
  | succ fuel ih =>
      rw [copySlots, show cursor + (fuel + 1) = cursor + 1 + fuel by omega]
      exact ih _ _ (copy_preserves_shift shift before) (by omega)

theorem loop_refines_reference : LoopExpected := by
  intro mem space count index
  by_cases valid : count ≤ capacity ∧ index < count
  · have status_ok : status count index = 0 := if_pos valid
    have init : shiftedPrefix mem mem space index index := by
      intro address
      rw [if_neg (by omega)]
    have shifted := copySlots_correct mem mem space index index (count - 1 - index) init (by omega)
    have last : index + (count - 1 - index) = count - 1 := by omega
    rw [last] at shifted
    unfold remove
    rw [if_pos valid]
    refine ⟨status_ok.symm, fun address => ?_⟩
    unfold memoryAfter nextCount storeCount
    simp only [status_ok, if_true]
    split
    · rfl
    · exact shifted address
  · simp [remove, status, valid, memoryAfter]

theorem max_copies {count index : Nat} (valid : count ≤ capacity ∧ index < count) :
    count - 1 - index ≤ 11 := by
  unfold capacity at valid
  omega

end Quic.RangeRemove
