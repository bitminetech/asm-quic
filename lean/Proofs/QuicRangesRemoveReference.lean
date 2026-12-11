import Expected.QuicRangesRemoveContract

namespace Quic.RangesRemove

theorem copy_bounds {list capacity entries cursor : Nat}
    (validCount : entries ≤ capacity) (remaining : cursor + 1 < entries) :
    list + 8 ≤ slotAddress list cursor ∧
    slotAddress list (cursor + 1) + 16 ≤ list + listSize capacity ∧
    slotAddress list cursor + 16 = slotAddress list (cursor + 1) := by
  simp only [slotAddress, listSize]
  omega

theorem copy_preserves_shift {old now : ByteMemory} {list index cursor : Nat}
    (shift : shiftedPrefix old now list index cursor) (before : index ≤ cursor) :
    shiftedPrefix old (copySlot now list cursor) list index (cursor + 1) := by
  intro address
  have h := shift address
  have h' := shift (address + 16)
  unfold copySlot
  by_cases w : slotAddress list cursor ≤ address ∧ address < slotAddress list (cursor + 1)
  · rw [if_pos w]
    have out : ¬ (slotAddress list index ≤ address + 16 ∧ address + 16 < slotAddress list cursor) := by
      omega
    rw [h', if_neg out]
    exact (if_pos ⟨by unfold slotAddress at *; omega, w.2⟩).symm
  · rw [if_neg w, h]
    have equivalent : (slotAddress list index ≤ address ∧ address < slotAddress list cursor) ↔
        (slotAddress list index ≤ address ∧ address < slotAddress list (cursor + 1)) := by
      unfold slotAddress at *
      omega
    simp only [equivalent]

theorem copySlots_correct (old now : ByteMemory) (list index cursor fuel : Nat)
    (shift : shiftedPrefix old now list index cursor) (before : index ≤ cursor) :
    shiftedPrefix old (copySlots list cursor now fuel) list index (cursor + fuel) := by
  induction fuel generalizing cursor now with
  | zero => simpa [copySlots] using shift
  | succ fuel ih =>
      rw [copySlots, show cursor + (fuel + 1) = cursor + 1 + fuel by omega]
      exact ih _ _ (copy_preserves_shift shift before) (by omega)

theorem loop_refines_reference : LoopExpected := by
  intro mem list index capacity
  let entries := count mem list
  by_cases valid : entries ≤ capacity ∧ index < entries
  · have status_ok : status entries index capacity = 0 := if_pos valid
    have init : shiftedPrefix mem mem list index index := by
      intro address
      rw [if_neg (by omega)]
    have shifted := copySlots_correct mem mem list index index (entries - 1 - index) init (by omega)
    have last : index + (entries - 1 - index) = entries - 1 := by omega
    rw [last] at shifted
    have entries_eq : count mem list = entries := rfl
    simp only [remove, entries_eq, if_pos valid, status_ok, true_and]
    intro address
    unfold byteAfter storeCount
    simp only [entries_eq, status_ok, if_true]
    split
    · rfl
    · exact shifted address
  · have invalid : ¬ (count mem list ≤ capacity ∧ index < count mem list) := valid
    simp [remove, status, invalid, byteAfter]

theorem max_copies {capacity count index : Nat} (supported : supportedCapacity capacity)
    (valid : count ≤ capacity ∧ index < count) :
    count - 1 - index ≤ 5 := by
  unfold supportedCapacity at supported
  omega

end Quic.RangesRemove
