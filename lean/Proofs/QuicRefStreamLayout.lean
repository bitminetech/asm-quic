import Expected.QuicRefStreamLayout
import Proofs.QuicStreamAtArithmetic

namespace Quic.RefStream

open Quic.Baseline

theorem selected_arithmetic (table : Address) (index : BitVec 32) :
    selected table index = table + index.setWidth 64 * 352 := by
  simpa [BitVec.add_comm, selected, Quic.StreamAt.Registered.Input.word] using
    (Quic.StreamAt.Registered.arithmetic ⟨table, index.setWidth 64⟩).symm

theorem selected_arm_scaling (table : Address) (index : BitVec 32) :
    table + ((index.setWidth 64 + ((index.setWidth 64 + (index.setWidth 64 <<< (2 : Nat))) <<< (1 : Nat))) <<< (5 : Nat)) =
      selected table index := by
  rw [Quic.StreamAt.Registered.scaled, selected_arithmetic]

theorem table_header_fits {base refOffset table count : Address}
    (layout : Layout base refOffset table count) : 944 ≤ layout.stateSize := by
  have table := layout.tablePosition
  have extent := layout.tableExtent
  have heap := layout.heapInState
  unfold StreamAt.tableOffset at table
  omega

theorem selected_fits {base refOffset table count : Address}
    (layout : Layout base refOffset table count) (index : BitVec 32)
    (valid : index.toNat < count.toNat) :
    (selected table index).toNat = table.toNat + index.toNat * 352 ∧
    (selected table index).toNat + 352 ≤ layout.stateSize ∧
    0 < (selected table index).toNat ∧
    (base + selected table index).toNat = base.toNat + (selected table index).toNat := by
  have tab := layout.tablePosition
  have extent := layout.tableExtent
  have heap := layout.heapInState
  have limit := layout.stateExtent
  unfold StreamAt.tableOffset at tab
  simp only [StreamAt.stride] at extent
  have slots : table.toNat + index.toNat * 352 + 352 ≤ layout.stateSize := by omega
  have nonWrap : table.toNat + index.toNat * 352 < 2 ^ 64 := by omega
  have low : (index.setWidth 64).toNat = index.toNat := by
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have h := index.isLt; omega)
  have selectedNat : (selected table index).toNat = table.toNat + index.toNat * 352 := by
    simp [selected, StreamAt.result, StreamAt.slotOffset, StreamAt.stride, low,
      Nat.mod_eq_of_lt nonWrap]
  refine ⟨selectedNat, by omega, by omega, ?_⟩
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt]
  omega

theorem result_of_path (table count : Address) (index : BitVec 32) (refGeneration : BitVec 16)
    (slot : Address → BitVec 32 × BitVec 32) :
    let off := selected table index
    let (used, gen) := slot off
    result table count index refGeneration slot =
      if path count index used (gen.setWidth 16) refGeneration = .live then off else 0 := by
  dsimp only
  by_cases bound : index.toNat < count.toNat
  · by_cases empty : (slot (selected table index)).1 = 0
    · simp [result, candidate, path, live, bound, selected] at empty ⊢
      simp [empty]
    · by_cases same : (slot (selected table index)).2.setWidth 16 = refGeneration <;>
        simp [selected] at empty same <;>
        simp [result, candidate, path, live, bound, selected, empty, same]
  · simp [result, candidate, path, bound]

end Quic.RefStream
