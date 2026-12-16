import Proofs.QuicRefAckedReset

namespace Quic.RefAcked.Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE)
open Quic.StreamDropRx (readLE_succ readLE_bound)
open Quic.RangesAdd (readWord)

private theorem splitLE (m : Bytes) (i n k : Nat) :
    readLE m i (n+k) = readLE m i n + 256^n * readLE m (i+n) k := by
  induction n generalizing i with
  | zero =>
    have z : readLE m i 0 = 0 := rfl
    simp [z]
  | succ n ih =>
    rw [Nat.succ_add,readLE_succ,readLE_succ m i n,ih,Nat.pow_succ',Nat.mul_add,
      Nat.mul_assoc,Nat.add_assoc,Nat.add_comm 1 n,Nat.add_assoc (m i).toNat]

theorem lowSix (m : Bytes) (i : Nat) :
    (readWord m i).toNat % 2^48 = readLE m i 6 := by
  rw [StreamAdvance.wordNat,splitLE m i 6 2]
  have bound := readLE_bound m i 6
  omega

theorem maskSix (m : Bytes) (i : Nat) :
    readWord m i &&& 0xffffffffffff = BitVec.ofNat 64 (readLE m i 6) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ofNat]
  change (readWord m i).toNat &&& (2^48-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,lowSix]
  have bound := readLE_bound m i 6
  omega

theorem shiftSix (m : Bytes) (i : Nat) :
    (readWord m i <<< (16 : Nat)) >>> (16 : Nat) = BitVec.ofNat 64 (readLE m i 6) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat,← lowSix]
  omega

theorem flagBit (v : UInt8) :
    v.toBitVec.setWidth 64 &&& 1 = BitVec.ofNat 64 (v.toNat % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  change (v.toNat % 2^64) &&& (2^1-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem lengthWord (m : Bytes) (i : Nat) :
    (BitVec.ofNat 16 (readLE m i 2)).setWidth 64 = BitVec.ofNat 64 (readLE m i 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  have bound := readLE_bound m i 2
  omega

end Quic.RefAcked.Registered
