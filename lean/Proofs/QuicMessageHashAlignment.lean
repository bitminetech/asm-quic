import Expected.QuicMessageHashMemory

namespace Quic.MessageHash

theorem nonzeroAlignment (a : BitVec 64) :
    (((a+732) ||| (a+616)) &&& 7) ≠ 0 := by
  intro eq
  rw [BitVec.and_or_distrib_right] at eq
  obtain ⟨x,y⟩ := BitVec.or_eq_zero_iff.mp eq
  have low (v : BitVec 64) (h : v &&& 7 = 0) : v.toNat % 8 = 0 := by
    have hz := congrArg BitVec.toNat h
    rw [BitVec.toNat_and] at hz
    exact (Nat.and_two_pow_sub_one_eq_mod v.toNat 3).symm.trans hz
  have p := low _ x
  have q := low _ y
  rw [BitVec.toNat_add] at p q
  change (a.toNat+732) % 2^64 % 8 = 0 at p
  change (a.toNat+616) % 2^64 % 8 = 0 at q
  omega

#print axioms nonzeroAlignment
end Quic.MessageHash
