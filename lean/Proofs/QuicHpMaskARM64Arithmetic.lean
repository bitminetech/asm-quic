import Expected.QuicHpMaskARM64

namespace Quic.HpMask.ARM64

private theorem lowNibble (address : BitVec 64) : (address &&& 15#64).toNat = address.toNat % 16 := by
  rw [BitVec.toNat_and]
  change address.toNat &&& (2^4 - 1) = address.toNat % 2^4
  exact Nat.and_two_pow_sub_one_eq_mod address.toNat 4

theorem aligned_add (a b : BitVec 64) (ha : a &&& 15#64 = 0#64) (hb : b &&& 15#64 = 0#64) :
    (a + b) &&& 15#64 = 0#64 := by
  have am := congrArg BitVec.toNat ha
  have bm := congrArg BitVec.toNat hb
  rw [lowNibble] at am bm
  change a.toNat % 16 = 0 at am
  change b.toNat % 16 = 0 at bm
  apply BitVec.eq_of_toNat_eq
  rw [lowNibble, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod]

  omega

theorem aligned_sub (a b : BitVec 64) (ha : a &&& 15#64 = 0#64) (hb : b &&& 15#64 = 0#64) :
    (a - b) &&& 15#64 = 0#64 := by
  have am := congrArg BitVec.toNat ha
  have bm := congrArg BitVec.toNat hb
  rw [lowNibble] at am bm
  change a.toNat % 16 = 0 at am
  change b.toNat % 16 = 0 at bm
  apply BitVec.eq_of_toNat_eq
  rw [lowNibble, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
  have bound := b.isLt
  simp only [BitVec.toNat_ofNat, Nat.zero_mod]

  omega

end Quic.HpMask.ARM64
