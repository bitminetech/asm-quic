import Proofs.QuicRecvPNReference
import Reference.QuicRangeInsert
import Reference.QuicRangeRemove

namespace Quic.RecvPN

set_option maxRecDepth 20000

def Update.InBounds (count : Nat) : Update → Prop
  | .duplicate => True
  | .insert index => index ≤ count
  | .lower index | .raise index => index < count
  | .bridge index => index + 1 < count

private theorem next_inBounds {u : Update} {n : Nat} (h : u.InBounds n) :
    u.next.InBounds (n + 1) := by
  cases u <;> simp [Update.next, Update.InBounds] at h ⊢ <;> omega

theorem select_inBounds (pn : Nat) (ranges : List Range) :
    (select pn ranges).InBounds ranges.length := by
  induction ranges with
  | nil => simp [select, Update.InBounds]
  | cons r rs ih =>
    unfold select
    split
    · split <;> simp [Update.InBounds]
    · split
      · trivial
      · split
        · cases rs with
          | nil => simp [Update.InBounds]
          | cons next remaining => by_cases joinNext : next.hi + 1 = pn <;> simp [Update.InBounds, joinNext]
        · simpa using next_inBounds ih

theorem linkedInsertArguments {pn i : Nat} {ranges : List Range}
    (capacityBound : ranges.length ≤ capacity) (selected : select pn ranges = .insert i) :
    RangeInsert.valid ranges.length i ∧ RangeInsert.status ranges.length i = 0 := by
  have indexBound := select_inBounds pn ranges
  rw [selected] at indexBound
  have valid : RangeInsert.valid ranges.length i := ⟨capacityBound, indexBound⟩
  exact ⟨valid, if_pos valid⟩

theorem linkedRemoveArguments {pn i : Nat} {ranges : List Range}
    (capacityBound : ranges.length ≤ capacity) (selected : select pn ranges = .bridge i) :
    i + 1 < ranges.length ∧ RangeRemove.status ranges.length (i + 1) = 0 := by
  have indexBound := select_inBounds pn ranges
  rw [selected] at indexBound
  exact ⟨indexBound, if_pos ⟨capacityBound, indexBound⟩⟩

theorem outcomeCapacity (count : Nat) (ranges : List Range) (pn : Nat)
    (imageLength : count = ranges.length) :
    ∀ seen next, receive count ranges pn = .recorded seen next → next.length ≤ capacity := by
  intro seen next h
  unfold receive at h
  split at h
  · contradiction
  · rename_i fit
    split at h
    · cases h
      omega
    · cases h
      exact (List.length_take_le _ _)

theorem decodedCount (mem : ByteMemory) (space count : Nat) :
    (decode mem space count).length = count := by simp [decode]

theorem resultCapacity {mem : ByteMemory} {space pn : Nat} {seen : Bool} {rs : List Range}
    (h : result mem space pn = .recorded seen rs) : rs.length ≤ capacity :=
  outcomeCapacity _ _ _ (decodedCount ..).symm _ _ h

theorem oversizedRollback {mem : ByteMemory} {space pn seen : Nat}
    (h : capacity < readWord mem (space + countOffset)) :
    status (result mem space pn) = 2 ∧ memoryAfter mem space seen (result mem space pn) = mem := by
  have bad : result mem space pn = .invalid := if_pos h
  rw [bad]
  exact ⟨rfl, rfl⟩

theorem spaceAndOutputFrame {mem : ByteMemory} {space pn seen addr : Nat}
    (noOutput : ¬ (seen ≤ addr ∧ addr < seen + 8))
    (noRanges : ¬ (space + countOffset ≤ addr ∧ addr < space + rangesOffset + 16 * capacity)) :
    memoryAfter mem space seen (result mem space pn) addr = mem addr := by
  have countFrame : ¬ (space + countOffset ≤ addr ∧ addr < space + countOffset + 8) := by
    unfold countOffset rangesOffset capacity at *
    omega
  cases h : result mem space pn with
  | invalid => rfl
  | recorded duplicate ranges =>
    have bound := resultCapacity h
    simp only [memoryAfter, if_neg noOutput]
    split
    · rfl
    split
    · rename_i inside
      have beyond : ranges.length ≤ (addr - (space + rangesOffset)) / 16 := by
        unfold rangesOffset countOffset at *
        omega
      rw [List.getElem?_eq_none (by exact beyond)]
    · rfl

end Quic.RecvPN
