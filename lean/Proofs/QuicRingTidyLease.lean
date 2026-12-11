import Expected.QuicRingTidyLease

namespace Quic.RingTidy

theorem word_lease : WordLeaseExpected := by
  intro metadata records metadataExtent recordsExtent capacity head count layout
  obtain ⟨_, _, metadataFits, recordsFits, metadataRoom, recordsRoom, _, capacityBound, _, _⟩ := layout
  unfold maximumCapacity at capacityBound
  unfold recordSize at recordsRoom
  constructor
  · intro off valid
    have within : off ≤ 16 := by simp at valid; omega
    have address : (metadata + BitVec.ofNat 64 off).toNat = metadata.toNat + off := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
        Nat.mod_eq_of_lt (by omega)]
    unfold ContainsAccess
    dsimp only
    rw [address]
    omega
  · intro i inside
    have shift : (BitVec.ofNat 64 i <<< 7).toNat = 128 * i := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
      simp only [Nat.shiftLeft_eq, Nat.reducePow]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    have slot : ((BitVec.ofNat 64 i <<< 7) + records + 16).toNat = records.toNat + 128 * i + 16 := by
      simp only [BitVec.toNat_add, shift, show (16 : BitVec 64).toNat = 16 by rfl]
      have start : 128 * i + records.toNat < 2^64 := by omega
      have last : 128 * i + records.toNat + 16 < 2^64 := by omega
      rw [Nat.mod_eq_of_lt start, Nat.mod_eq_of_lt last, Nat.add_comm (128 * i)]
    unfold ContainsAccess
    dsimp only
    rw [slot]
    omega

end Quic.RingTidy

namespace Quic.RingTidy

theorem data_lease : DataLeaseExpected := by
  intro metadata records metadataExtent recordsExtent capacity head count slots returnSlot layout bounded
  obtain ⟨words, info⟩ := word_lease metadata records metadataExtent recordsExtent capacity head count layout
  have first := words 0 (by simp)
  have second := words 8 (by simp)
  have third := words 16 (by simp)
  have first' : ContainsAccess metadata.toNat metadataExtent (metadata, 8) := by
    have same : metadata + BitVec.ofNat 64 0 = metadata := BitVec.add_zero metadata
    rw [same] at first
    exact first
  refine ⟨?_, rfl, ?_⟩
  · intro event member
    simp only [AccessShape, List.mem_append] at member
    rcases member with (fixed | probe) | ret
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at fixed
      rcases fixed with e | e | e
      · exact .inl (e.symm ▸ first')
      · exact .inl (e.symm ▸ second)
      · exact .inl (e.symm ▸ third)
    · obtain ⟨i, known, rfl⟩ := List.mem_map.mp probe
      exact .inr (.inl (info i (bounded i known)))
    · cases returnSlot with
      | none => simp at ret
      | some sp =>
        have same : event = (sp, 8) := by simpa using ret
        subst event
        exact .inr (.inr ⟨sp, rfl, Nat.le_refl _, Nat.le_refl _⟩)
  · intro event member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with e | e
    · exact e.symm ▸ second
    · exact e.symm ▸ third

end Quic.RingTidy
