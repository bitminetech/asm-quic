import Expected.QuicSlotArithmetic

namespace Quic.Slot

theorem candidate_address : AddressExpected := by
  intro kind state table count stride handle size layout inRange
  dsimp
  have stridePositive : 8 ≤ stride.toNat := by
    rw [layout.strideValue]
    cases kind <;> decide
  have slotEnd : (index handle + 1) * stride.toNat ≤ count.toNat * stride.toNat :=
    Nat.mul_le_mul_right _ (by omega)
  have slotExtent : slotOffset table stride handle + stride.toNat ≤ size := by
    unfold slotOffset
    rw [Nat.add_mul, Nat.one_mul] at slotEnd
    have := layout.tableExtent
    omega
  have offsetBound : slotOffset table stride handle < 2 ^ 64 := by
    have := layout.stateExtent
    omega
  have offNat : (candidate table stride handle).toNat = slotOffset table stride handle := by
    simp [candidate, Nat.mod_eq_of_lt offsetBound]
  have addrNat : (state + candidate table stride handle).toNat =
      state.toNat + (candidate table stride handle).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt]
    rw [offNat]
    have := layout.stateExtent
    omega
  have offAligned : slotOffset table stride handle % 8 = 0 := by
    rw [slotOffset, Nat.add_mod, layout.tableAligned, Nat.zero_add, Nat.mod_mod, Nat.mul_mod,
      layout.strideValue]
    cases kind <;> simp [TableKind.stride]
  refine ⟨?_, offNat, addrNat, ?_, ?_, stridePositive⟩
  · intro zero
    rw [zero] at offNat
    unfold slotOffset at offNat
    have := layout.tablePosition
    simp at offNat
    omega
  · change (state + candidate table stride handle).toNat % 8 = 0
    rw [addrNat, offNat, Nat.add_mod, layout.stateAligned, offAligned]
  · change (state + candidate table stride handle).toNat + stride.toNat ≤ state.toNat + size
    rw [addrNat, offNat]
    omega

end Quic.Slot
