import Reference.QuicConnIndex

namespace Quic.ConnIndex

private theorem index_bound {table slot : BitVec 64} (layout : Layout table slot) :
    layout.index.toNat < 65536 :=
  Nat.lt_trans layout.connection.indexInTable layout.connection.connectionsBounded

private theorem delta {table slot : BitVec 64} (layout : Layout table slot) :
    table.toNat ≤ slot.toNat ∧ slot.toNat - table.toNat = layout.index.toNat * 2520 := by
  have tablePos := layout.connection.tablePosition
  have idx := index_bound layout
  have slotPos := congrArg BitVec.toNat layout.slotPosition
  simp only [Quic.ConnAt.tableOffset] at tablePos
  simp only [Quic.ConnAt.result, Quic.ConnAt.slotOffset, Quic.ConnAt.stride,
    BitVec.toNat_ofNat] at slotPos
  rw [Nat.mod_eq_of_lt (by omega)] at slotPos
  omega

theorem inverse {table slot : BitVec 64} (layout : Layout table slot) :
    result table slot = layout.index := by
  apply BitVec.eq_of_toNat_eq
  rw [result, BitVec.toNat_ofNat, (delta layout).2]
  simp only [Quic.ConnAt.stride]
  have idx := index_bound layout
  omega

theorem arithmetic {table slot : BitVec 64} (layout : Layout table slot) :
    ((slot - table) * 106523) >>> (28 : Nat) = result table slot := by
  rw [inverse layout]
  apply BitVec.eq_of_toNat_eq
  have h := delta layout
  have order : table ≤ slot := h.1
  have idx := index_bound layout
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul,
    BitVec.toNat_sub_of_le order, h.2]
  change ((layout.index.toNat * 2520 * 106523) % 2^64) / 2^28 = layout.index.toNat
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem fits_destination {table slot : BitVec 64} (layout : Layout table slot) (width : Nat)
    (widthOk : width = 2 ∨ width = 8) :
    BitVec.ofNat 64 (layout.index.toNat % 2^(8*width)) = layout.index := by
  have bound := index_bound layout
  rcases widthOk with rfl | rfl <;>
    apply BitVec.eq_of_toNat_eq <;> rw [BitVec.toNat_ofNat] <;> omega

end Quic.ConnIndex
