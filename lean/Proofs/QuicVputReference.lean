import Requirements.QuicVput
import Proofs.QuicVlenReference

namespace Quic.Vput

open EthLib.Networking.Quic (Varint)

def tagged (value : BitVec 64) : BitVec 64 :=
  value ||| (if widthClass value = 1 then 0 else if widthClass value = 2 then 0x4000 else
    if widthClass value = 4 then 0x80000000 else 0xC000000000000000)

def lowByte (value : BitVec 64) (i : Nat) : UInt8 :=
  UInt8.ofBitVec ((value >>> (8 * i)).setWidth 8)

/-- In memory order, the loop writes these bytes from right to left. -/
def loopBytes (value : BitVec 64) (width : Nat) : List UInt8 :=
  (List.range width).reverse.map (lowByte value)

theorem width_eq (value : UInt64) (bound : value.toNat < 2 ^ 62) :
    widthClass value.toBitVec = Quic.Vlen.width value bound := by
  rw [Quic.Vlen.width_cases]
  rfl

@[simp] theorem loopBytes_length (value : BitVec 64) (width : Nat) :
    (loopBytes value width).length = width := by
  simp [loopBytes]

theorem loopBytes_get (value : BitVec 64) {width i : Nat} (h : i < width) :
    (loopBytes value width)[i]'(by simpa using h) = lowByte value (width - 1 - i) := by
  unfold loopBytes
  rw [List.getElem_map, List.getElem_reverse]
  simp

theorem lowByte_nat (value : BitVec 64) (i : Nat) :
    lowByte value i = UInt8.ofNat (value.toNat / 2 ^ (8 * i)) := by
  unfold lowByte
  rw [← BitVec.ofNat_toNat 8 (value >>> (8 * i))]
  simp [UInt8.ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem lowByte_or (value tag : BitVec 64) (i : Nat) :
    (lowByte (value ||| tag) i).toBitVec =
      (lowByte value i).toBitVec ||| (lowByte tag i).toBitVec := by
  simp [lowByte, BitVec.ushiftRight_or_distrib, BitVec.setWidth_or]

private theorem byte_prefix (byte : BitVec 8) (selector : Nat)
    (h : byte.toNat < 64) (hs : selector < 4) :
    BitVec.ofNat 8 (64 * selector) + byte = byte ||| BitVec.ofNat 8 (64 * selector) := by
  have octet : 64 * selector < 256 := by omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_or, Nat.mod_eq_of_lt octet]
  have hor := Nat.two_pow_add_eq_or_of_lt (i := 6) (a := selector) h
  rw [Nat.or_comm]
  change (64 * selector + byte.toNat) % 256 = (64 * selector) ||| byte.toNat
  rw [Nat.mod_eq_of_lt (by omega : 64 * selector + byte.toNat < 256)]
  simpa [Nat.mul_comm] using hor

private theorem first_lt (v : BitVec 64) (i : Nat) (h : v.toNat < 64 * 2 ^ (8 * i)) :
    (lowByte v i).toBitVec.toNat < 64 := by
  have q : v.toNat / 2 ^ (8 * i) < 64 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr h
  simpa [lowByte_nat, UInt8.ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v.toNat / 2 ^ (8 * i) < 256)] using q

private theorem tailMatches (v tag : BitVec 64) (i : Nat)
    (noTag : (lowByte tag i).toBitVec = 0) :
    UInt8.ofNat (v.toNat / 2 ^ (8 * i)) = lowByte (v ||| tag) i := by
  apply UInt8.eq_of_toBitVec_eq
  rw [lowByte_or, noTag]
  change _ = (lowByte v i).toBitVec ||| 0#8
  rw [BitVec.or_zero, lowByte_nat]

private theorem tailMatchesZero (v tag : BitVec 64)
    (noTag : (lowByte tag 0).toBitVec = 0) :
    UInt8.ofNat v.toNat = lowByte (v ||| tag) 0 := by
  simpa using tailMatches v tag 0 noTag

private theorem firstMatches (v tag : BitVec 64) (i prefixByte : Nat)
    (tagByte : (lowByte tag i).toBitVec = BitVec.ofNat 8 prefixByte)
    (combine : ∀ b : BitVec 8, b.toNat < 64 →
      BitVec.ofNat 8 prefixByte + b = b ||| BitVec.ofNat 8 prefixByte)
    (bound : v.toNat < 64 * 2 ^ (8 * i)) :
    UInt8.ofNat (prefixByte + v.toNat / 2 ^ (8 * i)) = lowByte (v ||| tag) i := by
  apply UInt8.eq_of_toBitVec_eq
  rw [lowByte_or, tagByte, ← combine _ (first_lt v i bound), lowByte_nat]
  simp [UInt8.ofNat, BitVec.ofNat_add]

/-- The exact shortest-width bridge to the tagged low-byte stores. -/
theorem encode_loopBytes (value : UInt64) (bound : value.toNat < 2 ^ 62) :
    encode value bound = loopBytes (tagged value.toBitVec) (widthClass value.toBitVec) := by
  let v := value.toBitVec
  change encode (UInt64.ofBitVec v) bound = loopBytes (tagged v) (widthClass v)
  change v.toNat < 2 ^ 62 at bound
  unfold encode Varint.encodeList Varint.minWidth widthClass tagged
  simp only [widthClass, UInt64.toNat_ofBitVec]
  split <;> rename_i h1
  · simpa [h1, Varint.encodeWithList, Varint.tailLength, EthLib.Base.ByteOrder.toBE,
      EthLib.Base.ByteOrder.toBE.go, loopBytes, List.range_succ] using (lowByte_nat v 0).symm
  split <;> rename_i h2
  · simp only [Varint.encodeWithList, Varint.tailLength, EthLib.Base.ByteOrder.toBE,
      EthLib.Base.ByteOrder.toBE.go, loopBytes]
    change [UInt8.ofNat (64 + v.toNat / 256),
      UInt8.ofNat v.toNat] =
      [lowByte (v ||| 0x4000) 1, lowByte (v ||| 0x4000) 0]
    simp only [List.cons.injEq, and_true]
    exact ⟨firstMatches v _ 1 64 (by decide) (fun b hb => byte_prefix b 1 hb (by decide)) h2,
      tailMatchesZero v _ (by decide)⟩
  split <;> rename_i h4
  · simp only [Varint.encodeWithList, Varint.tailLength, EthLib.Base.ByteOrder.toBE,
      EthLib.Base.ByteOrder.toBE.go, Nat.div_div_eq_div_mul, loopBytes]
    change [UInt8.ofNat (128 + v.toNat / 16777216),
      UInt8.ofNat (v.toNat / 65536),
      UInt8.ofNat (v.toNat / 256),
      UInt8.ofNat v.toNat] =
      [lowByte (v ||| 0x80000000) 3, lowByte (v ||| 0x80000000) 2, lowByte (v ||| 0x80000000) 1, lowByte (v ||| 0x80000000) 0]
    simp only [List.cons.injEq, and_true]
    exact ⟨firstMatches v _ 3 128 (by decide) (fun b hb => byte_prefix b 2 hb (by decide)) h4,
      tailMatches v _ 2 (by decide), tailMatches v _ 1 (by decide), tailMatchesZero v _ (by decide)⟩
  · simp only [Varint.encodeWithList, Varint.tailLength, EthLib.Base.ByteOrder.toBE,
      EthLib.Base.ByteOrder.toBE.go, Nat.div_div_eq_div_mul, loopBytes]
    change [UInt8.ofNat (192 + v.toNat / 72057594037927936),
      UInt8.ofNat (v.toNat / 281474976710656),
      UInt8.ofNat (v.toNat / 1099511627776),
      UInt8.ofNat (v.toNat / 4294967296),
      UInt8.ofNat (v.toNat / 16777216),
      UInt8.ofNat (v.toNat / 65536),
      UInt8.ofNat (v.toNat / 256),
      UInt8.ofNat v.toNat] =
      [lowByte (v ||| 0xc000000000000000) 7, lowByte (v ||| 0xc000000000000000) 6, lowByte (v ||| 0xc000000000000000) 5, lowByte (v ||| 0xc000000000000000) 4, lowByte (v ||| 0xc000000000000000) 3, lowByte (v ||| 0xc000000000000000) 2, lowByte (v ||| 0xc000000000000000) 1, lowByte (v ||| 0xc000000000000000) 0]
    simp only [List.cons.injEq, and_true]
    exact ⟨firstMatches v _ 7 192 (by decide) (fun b hb => byte_prefix b 3 hb (by decide)) bound,
      tailMatches v _ 6 (by decide), tailMatches v _ 5 (by decide), tailMatches v _ 4 (by decide),
      tailMatches v _ 3 (by decide), tailMatches v _ 2 (by decide), tailMatches v _ 1 (by decide),
      tailMatchesZero v _ (by decide)⟩

theorem result_cases (value available : BitVec 64) (bound : value.toNat < 2 ^ 62) :
    result (UInt64.ofBitVec value) (UInt64.ofBitVec available) bound =
      if fits value available then .ok (loopBytes (tagged value) (widthClass value)) else .error 1 := by
  rw [result, ← width_eq, encode_loopBytes]
  unfold fits
  by_cases enough : widthClass value ≤ available.toNat <;> simp_all

#print axioms encode_loopBytes
#print axioms result_cases

end Quic.Vput
