import Reference.QuicShellWait

namespace Quic.ShellWait

theorem parts (us : Nat) (valid : us ≤ 60000000) :
    let x := BitVec.ofNat 64 us
    x / 1000000 = BitVec.ofNat 64 (us / 1000000) ∧
    x % 1000000 * 1000 = BitVec.ofNat 64 (us % 1000000 * 1000) ∧
    (x - x / 1000000 * 1000000) * 1000 = BitVec.ofNat 64 (us % 1000000 * 1000) := by
  have input : (BitVec.ofNat 64 us).toNat = us := Nat.mod_eq_of_lt (by omega)
  have sec : BitVec.ofNat 64 us / 1000000 = BitVec.ofNat 64 (us / 1000000) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv,input,BitVec.toNat_ofNat]
    change us / 1000000 = us / 1000000 % 2^64
    omega
  have micros : BitVec.ofNat 64 us % 1000000 = BitVec.ofNat 64 (us % 1000000) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod,input,BitVec.toNat_ofNat]
    change us % 1000000 = us % 1000000 % 2^64
    omega
  have sum := congrArg (BitVec.ofNat 64) (Nat.mod_add_div us 1000000)
  rw [Nat.mul_comm,BitVec.ofNat_add,BitVec.ofNat_mul] at sum
  refine ⟨sec,?_,?_⟩
  · rw [micros,BitVec.ofNat_mul];rfl
  · rw [sec,← sum,BitVec.ofNat_mul];bv_omega

theorem roundMillis (us : Nat) (valid : us ≤ 60000000) :
    (BitVec.ofNat 64 us + 999) / 1000 = BitVec.ofNat 64 (millis us) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_udiv,BitVec.toNat_add,BitVec.toNat_ofNat,millis]
  change ((us % 2^64 + 999) % 2^64) / 1000 = ((us+999) / 1000) % 2^64
  omega

end Quic.ShellWait
