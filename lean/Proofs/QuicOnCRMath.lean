import Proofs.QuicOnCRWalk

namespace Quic.OnCR
open Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)

theorem octet_small (r : Bytes) (j : Nat) : octet r j < 256 := (r j).toBitVec.isLt

theorem pair_small (r : Bytes) (j : Nat) : pair r j < 65536 := by
  have := octet_small r j
  have := octet_small r (j+1)
  unfold pair
  omega

theorem widen (r : Bytes) (j : Nat) :
    (r j).toBitVec.zeroExtend 64 = BitVec.ofNat 64 (octet r j) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := octet_small r j; omega)]
  rfl

theorem assemble (r : Bytes) (j : Nat) :
    ((r j).toBitVec.zeroExtend 64 <<< 8) + (r (j+1)).toBitVec.zeroExtend 64 =
      BitVec.ofNat 64 (pair r j) := by
  rw [widen,widen,BitVec.shiftLeft_eq_mul_twoPow]
  unfold pair
  rw [BitVec.ofNat_add,BitVec.ofNat_mul]
  rfl

theorem value {i : Nat} (h : i < 2^64) : (BitVec.ofNat 64 i).toNat = i :=
  Nat.mod_eq_of_lt h

theorem same (x y : Address) : (x = y) = (x.toNat = y.toNat) :=
  propext BitVec.toNat_inj.symm

theorem bit0 {n : Nat} (h : n < 2^64) :
    (BitVec.ofNat 64 n &&& 1 = 0) ↔ n % 2 = 0 := by
  rw [same, BitVec.toNat_and, value h]
  change (n &&& (2^1 - 1)) = 0 ↔ _
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem maskBit {n : Nat} (h : n ≤ 57) :
    ((0x20a3e000039c403#64 >>> n) &&& 1 ≠ 0) ↔ forbidden n = true := by
  have table : ∀ i : Fin 58,
      ((0x20a3e000039c403#64 >>> i.val) &&& 1 ≠ 0) ↔ forbidden i.val = true := by
    decide +kernel
  exact table ⟨n,by omega⟩

end Quic.OnCR
