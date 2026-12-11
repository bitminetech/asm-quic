import Requirements.QuicOnAck

namespace Quic.OnAck

open Quic.Baseline (Region)

theorem physicalSlot_lt {head capacity index : Nat}
    (hhead : head < capacity) (hindex : index < capacity) :
    PhysicalSlot head capacity index < capacity := by
  unfold PhysicalSlot
  split <;> omega

theorem physicalSlot_injective {head capacity a b : Nat}
    (_hhead : head < capacity) (ha : a < capacity) (hb : b < capacity)
    (eq : PhysicalSlot head capacity a = PhysicalSlot head capacity b) : a = b := by
  unfold PhysicalSlot at eq
  split at eq <;> split at eq <;> omega

theorem range_words_fit (r : Regions) (l : Layout r) (i : Nat) (hi : i < l.rangeCount)
    (j : Nat) (hj : j < 2) : i * rangeStride + 8 * j + 8 ≤ r.ranges.size := by
  have h := l.rangesFit
  unfold rangeStride at *
  omega

theorem record_words_fit (r : Regions) (l : Layout r) (i : Nat) (hi : i < l.ringCount)
    (j : Nat) (hj : j < 16) :
    PhysicalSlot l.ringHead l.ringCapacity i * recordStride + 8 * j + 8 ≤ r.ring.size := by
  have h := l.ringFits (l.ringAllocation (by omega))
  have hcount := l.ringCountFits
  have hslot := physicalSlot_lt (l.ringHeadFits (by omega)) (by omega : i < l.ringCapacity)
  unfold recordStride at *
  omega

theorem trailer_words_fit (r : Regions) (l : Layout r) (allocated : l.ringAllocated = true)
    (j : Nat) (hj : j < 3) :
    l.ringCapacity * recordStride + 8 * j + 8 ≤ r.ring.size := by
  have h := l.ringFits allocated
  unfold ringTrailerSize at h
  omega

theorem history_words_fit (r : Regions) (l : Layout r) (i : Nat) (hi : i < l.historyCount)
    (j : Nat) (hj : j < 3) : i * historyStride + 8 * j + 8 ≤ r.history.size := by
  have fits := l.historyFits
  have count := l.historyCountFits
  unfold historyStride at *
  omega

theorem address_in_region (r : Region) (valid : r.Valid) (offset : Nat) (fit : offset < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 offset) := by
  unfold Region.Valid at valid
  unfold Region.Contains
  have h : offset < 2 ^ 64 := by omega
  have hsum : r.base.toNat + offset < 2 ^ 64 := by omega
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt hsum]
  omega

theorem scratch_marker_after_mark (info : BitVec 64) (clear : info.getLsbD 27 = false) :
    (markBatch info).getLsbD 27 = info.getLsbD 26 := by
  unfold markBatch ackBatchMask
  split <;> simp_all

private theorem marker_bits (i : Fin 64) :
    (134217728#64).getLsbD i = (i.val == 27) ∧
    (18446744073575333887#64).getLsbD i = (i.val != 27) := by
  decide +revert +kernel

theorem scratch_marker_roundtrip (info : BitVec 64) (clear : info.getLsbD 27 = false) :
    clearBatch (markBatch info) = info := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  obtain ⟨hmark, hclear⟩ := marker_bits ⟨i, hi⟩
  change (134217728#64).getLsbD i = (i == 27) at hmark
  change (18446744073575333887#64).getLsbD i = (i != 27) at hclear
  unfold clearBatch markBatch ackBatchMask
  change (((if info.getLsbD 26 then info ||| 134217728 else info) &&&
    18446744073575333887) : BitVec 64).getLsbD i = info.getLsbD i
  by_cases atMarker : i = 27
  · subst i
    split <;> simp_all
  · have h : (i == 27) = false := by
      simp [atMarker]
    split <;> simp_all

private theorem ack_bit (i : Fin 64) : (4#64).getLsbD i = (i.val == 2) := by
  decide +revert +kernel

theorem history_mark_preserves_space (info : BitVec 64) :
    markHistory info &&& 3 = info &&& 3 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have a := ack_bit ⟨i, hi⟩
  change (4#64).getLsbD i = (i == 2) at a
  by_cases atAck : i = 2
  · subst i
    simp [markHistory]
  · have h : (i == 2) = false := by simp [atAck]
    simp [markHistory, a, h]

theorem history_mark_acknowledged (info : BitVec 64) :
    (markHistory info).getLsbD 2 = true := by
  simp [markHistory]

end Quic.OnAck
