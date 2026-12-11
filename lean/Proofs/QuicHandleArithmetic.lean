import Reference.QuicHandle

namespace Quic.Handle

set_option maxRecDepth 8192

private theorem connectionDelta {table slot : BitVec 64} (position : Quic.ConnIndex.Layout table slot) :
    table ≤ slot ∧ slot.toNat - table.toNat = position.index.toNat * 2520 ∧
      position.index.toNat < 65536 := by
  have tablePosition := position.connection.tablePosition
  have indexBound := Nat.lt_trans position.connection.indexInTable position.connection.connectionsBounded
  have slotPosition := congrArg BitVec.toNat position.slotPosition
  simp only [Quic.ConnAt.tableOffset] at tablePosition
  simp only [Quic.ConnAt.result, Quic.ConnAt.slotOffset, Quic.ConnAt.stride, BitVec.toNat_ofNat] at slotPosition
  rw [Nat.mod_eq_of_lt (by omega)] at slotPosition
  change table.toNat ≤ slot.toNat ∧ _
  omega

private theorem streamDelta {table slot : BitVec 64} (position : Quic.StreamIndex.Layout table slot) :
    table ≤ slot ∧ slot.toNat - table.toNat = position.index.toNat * 352 ∧
      position.index.toNat < 1048576 := by
  have tablePosition := position.stream.tablePosition
  have indexBound := Nat.lt_of_lt_of_le position.stream.indexInTable position.stream.streamsBounded
  have slotPosition := congrArg BitVec.toNat position.slotPosition
  simp only [Quic.StreamAt.tableOffset] at tablePosition
  simp only [Quic.StreamAt.result, Quic.StreamAt.slotOffset, Quic.StreamAt.stride, BitVec.toNat_ofNat] at slotPosition
  have tableExtent := position.stream.tableExtent
  have heapInState := position.stream.heapInState
  have stateExtent := position.stream.stateExtent
  have indexInTable := position.stream.indexInTable
  simp only [Quic.StreamAt.stride] at tableExtent
  rw [Nat.mod_eq_of_lt (by omega)] at slotPosition
  change table.toNat ≤ slot.toNat ∧ _
  omega

def multiplier (stride : BitVec 64) : BitVec 64 :=
  if stride = 352 then 762601 else 106523

theorem scaledIndex {table stride slot : BitVec 64} (layout : Layout table stride slot) :
    (((slot - table) * multiplier stride) >>> (28 : Nat)).toNat =
      (slot.toNat - table.toNat) / stride.toNat ∧
    (((slot - table) * multiplier stride) >>> (28 : Nat)).toNat < 2^32 := by
  cases layout with
  | connection position strideValue =>
    obtain ⟨order, delta, indexBound⟩ := connectionDelta position
    have strideWord : stride = 2520 := BitVec.eq_of_toNat_eq strideValue
    rw [strideWord, multiplier, if_neg (by decide)]
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul,
      BitVec.toNat_sub_of_le order, delta]
    change (position.index.toNat * 2520 * 106523 % 2^64) / 2^28 =
      position.index.toNat * 2520 / 2520 ∧
      (position.index.toNat * 2520 * 106523 % 2^64) / 2^28 < 2^32
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  | stream position strideValue =>
    obtain ⟨order, delta, indexBound⟩ := streamDelta position
    have strideWord : stride = 352 := BitVec.eq_of_toNat_eq strideValue
    rw [strideWord, multiplier, if_pos rfl]
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul,
      BitVec.toNat_sub_of_le order, delta]
    change (position.index.toNat * 352 * 762601 % 2^64) / 2^28 =
      position.index.toNat * 352 / 352 ∧
      (position.index.toNat * 352 * 762601 % 2^64) / 2^28 < 2^32
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

private theorem pack (index : BitVec 64) (generation : BitVec 32)
    (bounded : index.toNat < 2^32) :
    index ||| (generation.zeroExtend 64 <<< (32 : Nat)) =
      BitVec.ofNat 64 (index.toNat + generation.toNat * 2^32) := by
  apply BitVec.eq_of_toNat_eq
  have generationBound := generation.isLt
  have wideBound : generation.toNat < 2^64 := by omega
  have highBound : generation.toNat * 2^32 < 2^64 := by omega
  have totalBound : index.toNat + generation.toNat * 2^32 < 2^64 := by omega
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt wideBound, Nat.shiftLeft_eq, Nat.mod_eq_of_lt highBound,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt totalBound]
  have hi : (index.toNat ||| generation.toNat * 2^32) / 2^32 = generation.toNat := by
    rw [Nat.or_div_two_pow, Nat.div_eq_of_lt bounded,
      Nat.mul_div_cancel _ (by decide), Nat.zero_or]
  have lo : (index.toNat ||| generation.toNat * 2^32) % 2^32 = index.toNat := by
    rw [Nat.or_mod_two_pow, Nat.mod_eq_of_lt bounded, Nat.mul_mod_left, Nat.or_zero]
  omega

theorem arithmetic {table stride slot : BitVec 64} (layout : Layout table stride slot)
    (generation : BitVec 32) :
    ((((slot - table) * multiplier stride) >>> (28 : Nat)) |||
      (generation.zeroExtend 64 <<< (32 : Nat))) = result table stride slot generation := by
  obtain ⟨exactIndex, indexBound⟩ := scaledIndex layout
  rw [pack _ _ indexBound, exactIndex, result]

end Quic.Handle
