import Requirements.QuicVget

namespace Quic.Vget
open EthLib.Networking.Quic (Varint)
open EthLib.Base

def tagWidth (first : BitVec 8) : Nat := 2 ^ (first.toNat / 64)

def appendByte (acc : Word) (byte : BitVec 8) : Word :=
  (acc <<< (8 : Nat)) ||| byte.zeroExtend 64

def firstPayload (first : BitVec 8) : Word :=
  (first &&& 63#8).zeroExtend 64

def tailBytes (readByte : Word → BitVec 8) (input : Word) (count : Nat) : List UInt8 :=
  (List.range count).map fun i => UInt8.ofBitVec (readByte (relativeAddress input (i + 1)))

def accumulator (readByte : Word → BitVec 8) (input : Word) (count : Nat) : Word :=
  (tailBytes readByte input count).foldl
    (fun acc byte => appendByte acc byte.toBitVec) (firstPayload (readByte input))

theorem widths (first : BitVec 8) :
    tagWidth first = 1 ∨ tagWidth first = 2 ∨ tagWidth first = 4 ∨ tagWidth first = 8 := by
  have bounded := first.isLt
  have h : first.toNat / 64 = 0 ∨ first.toNat / 64 = 1 ∨
      first.toNat / 64 = 2 ∨ first.toNat / 64 = 3 := by omega
  rcases h with h | h | h | h <;> simp [tagWidth, h]

theorem width_bounds (first : BitVec 8) : 1 ≤ tagWidth first ∧ tagWidth first ≤ 8 := by
  rcases widths first with h | h | h | h <;> simp [h]

theorem accumulator_zero (readByte : Word → BitVec 8) (input : Word) :
    accumulator readByte input 0 = firstPayload (readByte input) := rfl

theorem accumulator_succ (readByte : Word → BitVec 8) (input : Word) (n : Nat) :
    accumulator readByte input (n + 1) =
      appendByte (accumulator readByte input n) (readByte (relativeAddress input (n + 1))) := by
  simp [accumulator, tailBytes, List.range_succ, List.foldl_append]

private theorem wire_succ (available : Word) (readByte : Word → BitVec 8) (input : Word)
    (positive : available ≠ 0#64) :
    wireBytes available readByte input =
      UInt8.ofBitVec (readByte input) :: tailBytes readByte input (available.toNat - 1) := by
  have hb : available.toNat ≠ 0 := fun h => positive (BitVec.eq_of_toNat_eq h)
  unfold wireBytes tailBytes
  conv => lhs; rw [show available.toNat = (available.toNat - 1) + 1 by omega]
  simp [List.range_succ_eq_map, relativeAddress, Nat.succ_eq_add_one]

private theorem tail_take (readByte : Word → BitVec 8) (input : Word) (needed length : Nat) :
    (tailBytes readByte input length).take needed = tailBytes readByte input (min needed length) := by
  simp [tailBytes, ← List.map_take, List.take_range]

private theorem appendByte_eq (word : Word) (b : BitVec 8) :
    appendByte word b = (word <<< (8 : Nat)) + b.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  have bounded : b.toNat < 2 ^ (8 : Nat) := b.isLt
  simp only [appendByte, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_add,
    BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : b.toNat < 2^64)]
  have shifted : (word.toNat <<< 8) % 2^64 = (word.toNat % 2^56) <<< 8 := by
    simp only [Nat.shiftLeft_eq]
    rw [Nat.mul_comm word.toNat, Nat.mul_comm (word.toNat % 2^56)]
    change (2^8 * word.toNat) % (2^8 * 2^56) = 2^8 * (word.toNat % 2^56)
    exact Nat.mul_mod_mul_left _ _ _
  have remainder : word.toNat % 2^56 < 2^56 := Nat.mod_lt _ (by decide)
  have totalBound : ((word.toNat % 2^56) <<< 8) + b.toNat < 2^64 := by
    simp only [Nat.shiftLeft_eq, Nat.reducePow] at *
    omega
  rw [shifted, ← Nat.shiftLeft_add_eq_or_of_lt bounded, Nat.mod_eq_of_lt totalBound]

private theorem fold_word (initial : Word) (bytes : List UInt8) :
    bytes.foldl (fun acc byte => appendByte acc byte.toBitVec) initial =
      BitVec.ofNat 64 (ByteOrder.ofBE.horner initial.toNat bytes) := by
  induction bytes generalizing initial with
  | nil => simp [ByteOrder.ofBE.horner]
  | cons byte rest ih =>
      simp only [List.foldl_cons, ByteOrder.ofBE.horner]
      rw [ih]
      change BitVec.ofNat 64 (ByteOrder.ofBE.horner (appendByte initial byte.toBitVec).toNat rest) =
        BitVec.ofNat 64 (ByteOrder.ofBE.horner (256 * initial.toNat + byte.toNat) rest)
      rw [ByteOrder.ofBE.horner_eq (appendByte initial byte.toBitVec).toNat rest,
        ByteOrder.ofBE.horner_eq (256 * initial.toNat + byte.toNat) rest, appendByte_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.zeroExtend,
        BitVec.toNat_setWidth, Nat.shiftLeft_eq, Nat.reducePow]
      simp only [Nat.mod_add_mod, Nat.add_mod_mod]
      rw [Nat.mul_comm initial.toNat 256]
      change (256 ^ rest.length * ((256 * initial.toNat + byte.toNat) % 2^64) +
          ByteOrder.ofBE.horner 0 rest) % 2^64 = _
      rw [← Nat.mod_add_mod (256 ^ rest.length * ((256 * initial.toNat + byte.toNat) % 2^64)),
        Nat.mul_mod_mod, Nat.mod_add_mod]

private theorem firstPayload_nat (first : BitVec 8) :
    (firstPayload first).toNat = first.toNat % 64 := by
  simpa [firstPayload, BitVec.toNat_and, Nat.mod_eq_of_lt (by have := first.isLt; omega : first.toNat < 2^64)] using
    (Nat.and_two_pow_sub_one_eq_mod first.toNat 6)

theorem decode_nonempty (available : Word) (readByte : Word → BitVec 8) (input : Word)
    (nonempty : available ≠ 0#64) :
    match reference (wireBytes available readByte input) with
    | .error status => status = 2 ∧ available.toNat < tagWidth (readByte input)
    | .ok (consumed, value, rest) =>
        consumed = tagWidth (readByte input) ∧ tagWidth (readByte input) ≤ available.toNat ∧
        BitVec.ofNat 64 value = accumulator readByte input (consumed - 1) ∧
        rest = (wireBytes available readByte input).drop consumed := by
  rw [wire_succ available readByte input nonempty]
  simp only [reference, Varint.decodeList]
  let first := readByte input
  let count := tagWidth first - 1
  have q : Varint.tailLength (Varint.selector (UInt8.ofBitVec first)) = count := rfl
  have positive := (width_bounds first).1
  have haveByte : 1 ≤ available.toNat := by
    have hb : available.toNat ≠ 0 := fun h => nonempty (BitVec.eq_of_toNat_eq h)
    omega
  by_cases h : ((tailBytes readByte input (available.toNat - 1)).take
      (Varint.tailLength (Varint.selector (UInt8.ofBitVec first)))).length =
        Varint.tailLength (Varint.selector (UInt8.ofBitVec first))
  · rw [dif_pos h]
    rw [q, tail_take] at h
    simp only [tailBytes, List.length_map, List.length_range] at h
    have fits : tagWidth first ≤ available.toNat := by omega
    have tm : min count (available.toNat - 1) = count := by omega
    have size : available.toNat - 1 + 1 - (available.toNat - 1 - count) = tagWidth first := by omega
    have lens : (tailBytes readByte input (available.toNat - 1)).length = available.toNat - 1 := by
      simp [tailBytes]
    simp only [List.length_cons, List.length_drop, lens]
    have q' : Varint.tailLength (Varint.selector (UInt8.ofBitVec (readByte input))) = count := q
    rw [q', size]
    refine ⟨rfl, fits, ?_, ?_⟩
    · change BitVec.ofNat 64 (Varint.valueOf (UInt8.ofBitVec first)
          ((tailBytes readByte input (available.toNat - 1)).take (tagWidth first - 1))) =
        accumulator readByte input (tagWidth first - 1)
      rw [tail_take, tm]
      unfold accumulator
      rw [fold_word, ByteOrder.ofBE.horner_eq, firstPayload_nat]
      simp [Varint.valueOf, q, ByteOrder.ofBE_eq_foldl, ByteOrder.ofBE.horner, tailBytes, Nat.mul_comm]
      rfl
    · change (tailBytes readByte input (available.toNat - 1)).drop count =
        (UInt8.ofBitVec first :: tailBytes readByte input (available.toNat - 1)).drop (tagWidth first)
      rw [show tagWidth first = count + 1 by omega, List.drop_succ_cons]
  · rw [dif_neg h]
    rw [q, tail_take] at h
    simp only [tailBytes, List.length_map, List.length_range] at h
    exact ⟨rfl, show available.toNat < tagWidth first by omega⟩

theorem reference_cases (available : Word) (readByte : Word → BitVec 8) (input : Word)
    (unchanged : α) (store : Word → Word → α) :
    let n := width available readByte input
    let fits := available ≠ 0 ∧ n ≤ available.toNat
    statusWord available readByte input = (if fits then 0 else 2) ∧
    writeReference available readByte input unchanged store =
      (if fits then store (BitVec.ofNat 64 n) (accumulator readByte input (n - 1)) else unchanged) := by
  dsimp only
  by_cases hz : available = 0#64
  · simp [hz, statusWord, writeReference, wireBytes, reference, Varint.decodeList]
  · have h := decode_nonempty available readByte input hz
    have w : width available readByte input = tagWidth (readByte input) := by simp [width, tagWidth, hz]
    cases result : reference (wireBytes available readByte input) with
    | error code =>
      rw [result] at h
      simp [statusWord, writeReference, result, h.1, Nat.not_le.mpr h.2, w]
    | ok result' =>
      rcases result' with ⟨consumed, value, tail⟩
      rw [result] at h
      simp [statusWord, writeReference, result, h.1, h.2.1, h.2.2.1, hz, w]

#print axioms decode_nonempty
#print axioms reference_cases
end Quic.Vget
