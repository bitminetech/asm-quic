import Reference.QuicSlot

namespace Quic.Slot

/-- Every eligible candidate has room for its full slot. Its relative
    offset and absolute address have no unsigned wrap. -/
def AddressExpected : Prop :=
  ∀ (kind : TableKind) (state table count stride handle : Word) size,
    Layout kind state table count stride size →
    index handle < count.toNat →
    let off := candidate table stride handle
    let address := state + off
    off ≠ 0 ∧ off.toNat = slotOffset table stride handle ∧
    address.toNat = state.toNat + off.toNat ∧
    address.toNat % 8 = 0 ∧
    address.toNat + stride.toNat ≤ state.toNat + size ∧ 8 ≤ stride.toNat

end Quic.Slot
