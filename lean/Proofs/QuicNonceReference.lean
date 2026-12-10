import Std.Tactic.BVDecide
import Reference.QuicNonce

namespace Quic.Nonce

theorem numberByte (number : BitVec 64) (i : Nat) :
    (UInt8.ofNat (number.toNat / 256 ^ i)).toBitVec =
      (number >>> (8 * i)).setWidth 8 := by
  change BitVec.ofNat 8 (number.toNat / 256 ^ i) = (number >>> (8 * i)).setWidth 8
  rw [← BitVec.ofNat_toNat 8 (number >>> (8 * i)), BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem outputBits (iv : Vector UInt8 12) (number : BitVec 64) (i : Fin 16) :
    (outputByte iv (UInt64.ofBitVec number) i).toBitVec =
      if h : i.val < 12 then
        (iv[i.val]'h).toBitVec ^^^ (number >>> (8 * (11 - i.val))).setWidth 8
      else 0 := by
  unfold outputByte
  split
  · rename_i h
    simp [nonce, numberByte]
  · rfl

end Quic.Nonce
