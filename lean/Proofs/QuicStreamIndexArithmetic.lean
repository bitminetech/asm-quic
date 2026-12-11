import Reference.QuicStreamIndex

namespace Quic.StreamIndex

private theorem index_bound {table slot : BitVec 64} (layout : Layout table slot) :
    layout.index.toNat < 1048576 :=
  Nat.lt_of_lt_of_le layout.stream.indexInTable layout.stream.streamsBounded

private theorem delta {table slot : BitVec 64} (layout : Layout table slot) :
    table.toNat ≤ slot.toNat ∧ slot.toNat - table.toNat = layout.index.toNat * 352 := by
  have tablePos := layout.stream.tablePosition
  have idx := index_bound layout
  have slotPos := congrArg BitVec.toNat layout.slotPosition
  simp only [Quic.StreamAt.tableOffset] at tablePos
  simp only [Quic.StreamAt.result, Quic.StreamAt.slotOffset, Quic.StreamAt.stride,
    BitVec.toNat_ofNat] at slotPos
  have tableExtent := layout.stream.tableExtent
  have heapInState := layout.stream.heapInState
  have stateExtent := layout.stream.stateExtent
  have indexInTable := layout.stream.indexInTable
  simp only [Quic.StreamAt.stride] at tableExtent
  rw [Nat.mod_eq_of_lt (by omega)] at slotPos
  omega

theorem inverse {table slot : BitVec 64} (layout : Layout table slot) :
    result table slot = layout.index := by
  apply BitVec.eq_of_toNat_eq
  rw [result, BitVec.toNat_ofNat, (delta layout).2]
  simp only [Quic.StreamAt.stride]
  have idx := index_bound layout
  omega

theorem arithmetic {table slot : BitVec 64} (layout : Layout table slot) :
    ((slot - table) * 762601) >>> (28 : Nat) = result table slot := by
  rw [inverse layout]
  apply BitVec.eq_of_toNat_eq
  have h := delta layout
  have order : table ≤ slot := h.1
  have idx := index_bound layout
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul,
    BitVec.toNat_sub_of_le order, h.2]
  change ((layout.index.toNat * 352 * 762601) % 2^64) / 2^28 = layout.index.toNat
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

end Quic.StreamIndex
