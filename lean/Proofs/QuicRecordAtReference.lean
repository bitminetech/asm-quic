import Expected.QuicRecordAtLayout

namespace Quic.RecordAt

theorem sum_toNat (base head capacity index : BitVec 64)
    (h : RingLayout base head capacity index) :
    (head + index).toNat = head.toNat + index.toNat := by
  have := h.boundedCapacity
  have := h.headInRange
  have := h.indexInRange
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]

theorem offset_oneWrap (base head capacity index : BitVec 64)
    (h : RingLayout base head capacity index) :
    let sum := head + index
    let slot := if sum.toNat < capacity.toNat then sum else sum - capacity
    base + (slot <<< (7 : Nat)) =
      (offset (.ofBitVec base) (.ofBitVec head) (.ofBitVec capacity) (.ofBitVec index)).toBitVec := by
  have bounded := h.boundedCapacity
  have headBound := h.headInRange
  have indexBound := h.indexInRange
  have sumNat := sum_toNat base head capacity index h
  have sumBound : (head + index).toNat < capacity.toNat + capacity.toNat := by omega
  have rem_eq : ((head + index).toNat % capacity.toNat) =
      if (head + index).toNat < capacity.toNat then (head + index).toNat
      else (head + index).toNat - capacity.toNat := by
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (by omega : capacity.toNat ≤ (head + index).toNat)]
      exact Nat.mod_eq_of_lt (by omega)
  have subNat (ge : capacity.toNat ≤ (head + index).toNat) :
      ((head + index) - capacity).toNat = (head + index).toNat - capacity.toNat := by
    rw [BitVec.toNat_sub_of_le (by exact ge)]
  have slot_eq : (if (head + index).toNat < capacity.toNat then
      head + index else head + index - capacity).toNat =
      (head.toNat + index.toNat) % capacity.toNat := by
    rw [← sumNat, rem_eq]
    split <;> simp_all
  dsimp only
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, slot_eq]
  simp only [offset, UInt64.toNat]
  have rlt : (head.toNat + index.toNat) % capacity.toNat < capacity.toNat :=
    Nat.mod_lt _ (by omega)
  have size := h.ringFits
  have room : ((head.toNat + index.toNat) % capacity.toNat) * 128 < 2 ^ 64 := by omega
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt room]
  rfl

theorem offset_maskWrap (base head capacity index : BitVec 64)
    (h : RingLayout base head capacity index) :
    let sum := head + index
    let below : BitVec 64 := if sum.toNat < capacity.toNat then 1 else 0
    base + ((sum - (capacity &&& (below - 1))) <<< (7 : Nat)) =
      (offset (.ofBitVec base) (.ofBitVec head) (.ofBitVec capacity) (.ofBitVec index)).toBitVec := by
  have hw := offset_oneWrap base head capacity index h
  dsimp only at hw ⊢
  split
  · simp only [if_pos ‹_›] at hw
    simpa using hw
  · simp only [if_neg ‹_›] at hw
    change base + ((head + index - (capacity &&& BitVec.allOnes 64)) <<< (7 : Nat)) = _
    rw [BitVec.and_allOnes]
    exact hw

end Quic.RecordAt
