import Expected.QuicRangeInsertContract

namespace Quic.RangeInsert

private theorem copy_preserves_suffix (old now : ByteMemory) (space cursor last : Nat)
    (positive : 0 < cursor) (bound : cursor ≤ last)
    (shifted : shiftedSuffix old now space cursor last) :
    shiftedSuffix old (copySlot now space cursor) space (cursor - 1) last := by
  intro a
  unfold copySlot
  have previous : cursor - 1 + 1 = cursor := by omega
  rw [previous]
  unfold shiftedSuffix at shifted
  simp only [slotAddress] at shifted ⊢
  by_cases current : space + 80 + 16 * cursor ≤ a ∧ a < space + 80 + 16 * (cursor + 1)
  · have lower : space + 80 + 16 * cursor ≤ a ∧ a < space + 80 + 16 * (last + 1) :=
      ⟨current.1, by omega⟩
    have outside : ¬ (space + 80 + 16 * (cursor + 1) ≤ a - 16 ∧
        a - 16 < space + 80 + 16 * (last + 1)) := by omega
    rw [if_pos current, if_pos lower, shifted, if_neg outside]
  · rw [if_neg current, shifted]
    by_cases upper : space + 80 + 16 * (cursor + 1) ≤ a ∧
        a < space + 80 + 16 * (last + 1)
    · have lower : space + 80 + 16 * cursor ≤ a ∧ a < space + 80 + 16 * (last + 1) :=
        ⟨by omega, upper.2⟩
      rw [if_pos upper, if_pos lower]
    · have outside : ¬ (space + 80 + 16 * cursor ≤ a ∧
          a < space + 80 + 16 * (last + 1)) := by omega
      rw [if_neg upper, if_neg outside]

private theorem copy_slots_suffix (old now : ByteMemory) (space cursor last fuel : Nat)
    (enough : fuel ≤ cursor) (bound : cursor ≤ last)
    (shifted : shiftedSuffix old now space cursor last) :
    shiftedSuffix old (copySlots space cursor now fuel) space (cursor - fuel) last := by
  induction fuel generalizing now cursor with
  | zero => simpa [copySlots] using shifted
  | succ fuel ih =>
    have next := ih (copySlot now space cursor) (cursor - 1) (by omega) (by omega)
      (copy_preserves_suffix old now space cursor last (by omega) bound shifted)
    have cursorEq : cursor - (fuel + 1) = cursor - 1 - fuel := by omega
    simpa only [copySlots, cursorEq] using next

theorem loop_refines_reference : LoopExpected := by
  intro mem space count index pn
  by_cases correct : valid count index
  · by_cases retained : index < capacity
    · let last := min count (capacity - 1)
      have cap : capacity = 12 := rfl
      have fits : index ≤ last := by
        have below := correct.2
        dsimp [last]
        omega
      have countEq : nextCount count index = last + 1 := by
        unfold nextCount
        rw [if_pos correct]
        dsimp [last]
        omega
      have suffix : shiftedSuffix mem (copySlots space last mem (last - index)) space index last := by
        have start : shiftedSuffix mem mem space last last := by
          intro a
          simp only [show ¬ (slotAddress space (last + 1) ≤ a ∧ a < slotAddress space (last + 1)) by omega, if_false]
        have mid := copy_slots_suffix mem mem space last last (last - index) (by omega) (by omega) start
        have finalCursor : last - (last - index) = index := by omega
        rwa [finalCursor] at mid
      simp only [insert, status, if_pos correct, if_pos retained, true_and]
      change storeCount (storeSingleton (copySlots space last mem (last - index)) space index pn)
        space (last + 1) = memoryAfter mem space count index pn
      funext a
      unfold storeCount memoryAfter
      have active : valid count index ∧ index < capacity := ⟨correct, retained⟩
      simp only [if_pos active, countEq]
      by_cases inCount : space + countOffset ≤ a ∧ a < space + countOffset + 8
      · simp only [if_pos inCount]
      · simp only [if_neg inCount]
        unfold storeSingleton shiftedSuffix at *
        by_cases inSlot : slotAddress space index ≤ a ∧ a < slotAddress space (index + 1)
        · simp only [if_pos inSlot]
        · simp only [if_neg inSlot, suffix]
    · simp [insert, status, correct, retained]
      funext a
      simp [memoryAfter, retained]
  · simp [insert, status, correct]
    funext a
    simp [memoryAfter, correct]

theorem caller_index : CallerIndexExpected := by
  intro count cursor bound scanned
  have indexBound : (if cursor < count then cursor else count) ≤ count := by
    split <;> omega
  have accepted : valid count (if cursor < count then cursor else count) := ⟨bound, indexBound⟩
  exact ⟨accepted, if_pos accepted⟩

theorem frame : FrameExpected := by
  intro mem space count index pn a
  constructor
  · rintro ⟨valid, retained, field | slots⟩
    · simp only [countOffset] at field
      unfold spaceSize
      omega
    · have limit : nextCount count index ≤ 12 := by simpa [nextCount, valid, capacity] using Nat.min_le_right (count + 1) 12
      simp only [slotAddress] at slots
      unfold spaceSize
      omega
  · intro outside
    by_cases active : valid count index ∧ index < capacity
    · unfold memoryAfter
      rw [if_pos active]
      have notCount : ¬ (space + countOffset ≤ a ∧ a < space + countOffset + 8) :=
        fun yes => outside ⟨active.1, active.2, Or.inl yes⟩
      rw [if_neg notCount]
      have indexFit : index + 1 ≤ nextCount count index := by
        have le := active.1.2
        have hi := active.2
        simp only [nextCount, if_pos active.1]
        omega
      have notSingleton : ¬ (slotAddress space index ≤ a ∧ a < slotAddress space (index + 1)) := by
        intro yes
        apply outside
        refine ⟨active.1, active.2, Or.inr ⟨yes.1, ?_⟩⟩
        simp only [slotAddress] at yes ⊢
        omega
      have notShift : ¬ (slotAddress space (index + 1) ≤ a ∧ a < slotAddress space (nextCount count index)) := by
        intro yes
        apply outside
        refine ⟨active.1, active.2, Or.inr ⟨?_, yes.2⟩⟩
        simp only [slotAddress] at yes ⊢
        omega
      rw [if_neg notSingleton, if_neg notShift]
    · exact if_neg active

end Quic.RangeInsert
