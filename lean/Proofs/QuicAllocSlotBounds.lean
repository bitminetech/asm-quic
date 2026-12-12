import Proofs.QuicAllocSlotReference

namespace Quic.AllocSlot.Registered
open Quic.Baseline

theorem toNat_offset (a : Address) (k : Nat) (fits : a.toNat + k < 2^64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  have bound : k < 2^64 := by omega
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt bound]

theorem fitsOffset {r : Region} (valid : r.Valid)
    {k w : Nat} (inside : k + w ≤ r.size) (nonzero : 0 < w) :
    RegionFits r (r.base + BitVec.ofNat 64 k) w := by
  have bound : r.base.toNat + k < 2^64 := by
    unfold Region.Valid at valid
    omega
  simp only [RegionFits, toNat_offset _ _ bound]
  omega

theorem subregionAccess {r : Region} {a : Address} {w : Nat}
    (valid : r.Valid) (fit : RegionFits r a w) {k : Nat} (hk : k < w) :
    r.Contains (a + BitVec.ofNat 64 k) := by
  unfold Region.Valid at valid
  unfold RegionFits at fit
  have h : a.toNat + k < 2^64 := by omega
  unfold Region.Contains
  rw [toNat_offset _ _ h]
  omega

theorem slotExtent {p : Public} {i w offset : Nat} (index : i < p.count)
    (inside : offset + w ≤ p.stride) :
    i * p.stride + offset + w ≤ p.tableRegion.size := by
  have h := Nat.mul_le_mul_right p.stride (Nat.succ_le_of_lt index)
  simp only [Nat.succ_mul] at h
  simp only [Public.tableRegion]
  omega

theorem skipCount_le (p : Public) (mem : Bytes)
    (sel : p.selected = select (tableBytes mem p.table.toNat) p.count p.stride)
    (stride : supportedStride p.stride) :
    (p.selected.map (· / p.stride)).getD p.count ≤ p.count := by
  cases h : p.selected with
  | none => exact Nat.le_refl _
  | some offset =>
    obtain ⟨i, rfl, iLt, _, _⟩ := select_spec _ _ _ _ (sel.symm.trans h)
    change i * p.stride / p.stride ≤ p.count
    rw [Nat.mul_comm, Nat.mul_div_cancel_left _ (supportedStride_pos stride)]
    exact Nat.le_of_lt iLt

theorem selectedExtent {p : Public} (mem : Bytes)
    (sel : p.selected = select (tableBytes mem p.table.toNat) p.count p.stride)
    {offset : Nat} (h : p.selected = some offset) :
    ∃ index, offset = index * p.stride ∧ index < p.count ∧ offset + p.stride ≤ p.tableRegion.size := by
  obtain ⟨i, rfl, iLt, _, _⟩ := select_spec _ _ _ _ (sel.symm.trans h)
  exact ⟨i, rfl, iLt, by simpa using (slotExtent iLt (by simp : 0 + p.stride ≤ p.stride) :
    i * p.stride + 0 + p.stride ≤ p.tableRegion.size)⟩

end Quic.AllocSlot.Registered
