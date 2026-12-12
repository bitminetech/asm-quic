import Proofs.QuicCryptoUnackedGeometry

namespace Quic.CryptoUnacked

open Quic.Baseline

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

private theorem ofLE_eq_foldr {k : Nat} (v : Vector UInt8 k) :
    EthLib.Base.ByteOrder.ofLE v = v.toList.foldr (fun b n => b.toNat + 256 * n) 0 := by
  unfold EthLib.Base.ByteOrder.ofLE
  rw [← Array.foldr_toList]
  rfl

private theorem toNat_append8 {n : Nat} (hi : BitVec n) (lo : BitVec 8) :
    (hi ++ lo).toNat = hi.toNat * 256 + lo.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt, Nat.shiftLeft_eq]

theorem readWord_concat (read : Address → BitVec 8) (a : Address) :
    readWord read a =
      read (address a 7) ++ read (address a 6) ++ read (address a 5) ++
        read (address a 4) ++ read (address a 3) ++ read (address a 2) ++
        read (address a 1) ++ read a := by
  let b (i : Nat) := read (address a i)
  have terms (i : Nat) : (b i).toNat < 256 := (b i).isLt
  have zero : b 0 = read a := by simp [b]
  rw [BitVec.toNat_eq]
  simp only [readWord, BitVec.toNat_ofNat, ofLE_eq_foldr,
    Vector.toList_ofFn, List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil,
    Fin.val_succ, Fin.val_zero, UInt8.toNat_ofBitVec, ← zero]
  change ((b 0).toNat + 256 * ((b 1).toNat + 256 * ((b 2).toNat + 256 *
    ((b 3).toNat + 256 * ((b 4).toNat + 256 * ((b 5).toNat + 256 *
    ((b 6).toNat + 256 * ((b 7).toNat + 256 * 0)))))))) % 2^64 =
      (b 7 ++ b 6 ++ b 5 ++ b 4 ++ b 3 ++ b 2 ++ b 1 ++ b 0).toNat
  simp only [toNat_append8]
  have h0 := terms 0
  have h1 := terms 1
  have h2 := terms 2
  have h3 := terms 3
  have h4 := terms 4
  have h5 := terms 5
  have h6 := terms 6
  have h7 := terms 7
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem packed_mask (x : UInt64) :
    x.toBitVec &&& 0xffffffffffff = (Frame.offset ⟨1, x⟩).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [Frame.offset, BitVec.toNat_and, UInt64.toNat_toBitVec]
  change x.toNat &&& (2^48 - 1) = x.toNat % 2^48 % 2^64
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : x.toNat % 2^48 < 2^64)]

end Quic.CryptoUnacked
