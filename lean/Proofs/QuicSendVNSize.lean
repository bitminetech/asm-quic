import Expected.QuicSendVNGeometry
import Proofs.QuicSendVNMemory

namespace Quic.SendVN
open Quic.Baseline

theorem lowMask (v : Address) :
    v &&& 7 = BitVec.ofNat 64 (v.toNat % 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ofNat]
  change v.toNat &&& (2^3-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  change v.toNat % 8 = _
  omega

theorem splitMask (v : Address) : (v &&& (-8)) + (v &&& 7) = v := by
  rw [BitVec.add_eq_or_of_and_eq_zero,← BitVec.and_or_distrib_left]
  · exact BitVec.and_allOnes
  · rw [BitVec.and_assoc,BitVec.and_comm _ (v &&& 7),BitVec.and_assoc]
    simp

theorem roundMask (n : Nat) :
    BitVec.ofNat 64 n &&& (-8) = BitVec.ofNat 64 (n/8*8) := by
  have eq := splitMask (BitVec.ofNat 64 n)
  have small : (BitVec.ofNat 64 n).toNat % 8 = n % 8 := by
    rw [BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  rw [lowMask,small] at eq
  have full : BitVec.ofNat 64 (n/8*8) + BitVec.ofNat 64 (n%8) = BitVec.ofNat 64 n := by
    rw [← BitVec.ofNat_add,show n/8*8+n%8 = n by omega]
  have cancel := congrArg (fun x : Address => x - BitVec.ofNat 64 (n%8)) (eq.trans full.symm)
  simpa only [BitVec.add_sub_cancel] using cancel

theorem packetWord (d s : Address) :
    d+s+11 = BitVec.ofNat 64 (packetSize d.toNat s.toNat) := by
  simp only [packetSize,BitVec.ofNat_add,BitVec.ofNat_toNat]
  bv_omega

theorem sizeWord (d s : Address) :
    (d+s+11+71) &&& (-8) = BitVec.ofNat 64 (actionSize d.toNat s.toNat) := by
  rw [packetWord,actionSize,← roundMask]
  simp only [BitVec.ofNat_add]
  congr 1
  bv_omega

theorem actionBounds {l : Layout} (d : l.d ≤ 20) (s : l.s ≤ 20) :
    80 ≤ actionSize l.d l.s ∧ actionSize l.d l.s ≤ 120 ∧ actionSize l.d l.s % 8 = 0 := by
  unfold actionSize packetSize
  omega

theorem Slice.get {f : Address → Prop} {a : Address} {n : Nat}
    (h : Slice f a n) (i : Nat) (hi : i < n) : f (offset a i) := by
  apply h.allowedAt
  have := h.bound
  rw [offset,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem Slice.word {f : Address → Prop} {a : Address} {n : Nat}
    (h : Slice f a n) (i : Nat) (hi : i+8 ≤ n) (j : Nat) (hj : j < 8) :
    f (offset a i + BitVec.ofNat 64 j) := by
  rw [show offset a i + BitVec.ofNat 64 j = offset a (i+j) from plus _ _ _]
  exact h.get _ (by omega)

end Quic.SendVN
