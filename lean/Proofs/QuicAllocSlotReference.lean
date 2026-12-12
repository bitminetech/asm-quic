import Expected.QuicAllocSlotContract

namespace Quic.AllocSlot

theorem supportedStride_pos {stride : Nat} (h : supportedStride stride) : 0 < stride := by
  rcases h with rfl | rfl <;> decide

theorem supportedStride_words {stride : Nat} (h : supportedStride stride) :
    8 * (stride / 8) = stride ∧ 2 ≤ stride / 8 ∧ stride / 8 ≤ 315 := by
  rcases h with rfl | rfl <;> decide

theorem select_none_iff (mem : Bytes) (count stride : Nat) :
    select mem count stride = none ↔
      ∀ index, index < count → available mem stride index = false := by
  unfold select
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  simp [List.mem_range]

theorem select_spec (mem : Bytes) (count stride offset : Nat)
    (h : select mem count stride = some offset) :
    ∃ index, offset = index * stride ∧ index < count ∧ available mem stride index = true ∧
      ∀ j, j < index → available mem stride j = false := by
  unfold select at h
  obtain ⟨i, hi, he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨good, as, bs, parts, prior⟩ := List.find?_eq_some_iff_append.mp hi
  have present : i ∈ List.range count := by rw [parts]; simp
  refine ⟨i, he.symm, List.mem_range.mp present, good, ?_⟩
  intro j ji
  have len : as.length = i := by
    have l : as.length < count := by
      have t := congrArg List.length parts
      simp at t
      omega
    have eq : (List.range count)[as.length]? = some i := by
      rw [parts, List.getElem?_append_right (Nat.le_refl _)]
      simp
    have hl : as.length < (List.range count).length := by simpa using l
    simpa [List.getElem?_eq_getElem hl] using eq
  have jin : j ∈ as := by
    have jl : j < as.length := by omega
    apply List.mem_iff_getElem.mpr
    refine ⟨j, jl, ?_⟩
    have r : (List.range count)[j]? = some as[j] := by
      rw [parts, List.getElem?_append_left jl, List.getElem?_eq_getElem jl]
    have jc := Nat.lt_trans ji (List.mem_range.mp present)
    have hc : j < (List.range count).length := by simpa using jc
    simpa [List.getElem?_eq_getElem hc] using r.symm
  simpa using prior j jin

namespace Registered

open Quic.Baseline

theorem reference_failure (mem : Bytes) (p : Public) (h : p.selected = none) :
    referenceBytes mem p = mem := by
  funext a
  simp [referenceBytes, h]

theorem reference_offset (mem : Bytes) (p : Public) (offset : Nat) (h : p.selected = some offset)
    (j : Nat) (hj : j < 8) :
    referenceBytes mem p (p.output.toNat + j) =
      (EthLib.Base.ByteOrder.toLE 8 offset).getD j 0 := by
  simp [referenceBytes, h, hj]

theorem reference_frame (mem : Bytes) (p : Public) (a : Nat) (h : ¬ Changed p a) :
    referenceBytes mem p a = mem a := by
  unfold referenceBytes
  cases good : p.selected with
  | none => rfl
  | some offset =>
    have output : ¬ (p.output.toNat ≤ a ∧ a < p.output.toNat + 8) :=
      fun hit => h ⟨offset, good, Or.inl hit⟩
    simp only [if_neg output]
    split
    · rename_i withinTable
      have notSlot : ¬ (offset ≤ a - p.table.toNat ∧ a - p.table.toNat < offset + p.stride) := by
        intro hit
        apply h
        refine ⟨offset, good, Or.inr ?_⟩
        omega
      simp [byteAfter, notSlot, tableBytes, Nat.add_sub_of_le withinTable.1]
    · rfl

theorem ref_status (selected : Option Nat) :
    (status selected).toBitVec = if selected = none then (1 : BitVec 64) else 0 := by
  cases selected <;> rfl

end Registered
end Quic.AllocSlot
