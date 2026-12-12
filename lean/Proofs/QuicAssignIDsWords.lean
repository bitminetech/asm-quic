import Proofs.QuicAssignIDsGeometry

namespace Quic.AssignIDs

theorem idCalc (server : Bool) (opened : Nat) :
    enabled server ||| (BitVec.ofNat 64 opened <<< 2) =
      BitVec.ofNat 64 (4 * opened + if server then 1 else 0) := by
  have shift : (BitVec.ofNat 64 opened <<< 2) = BitVec.ofNat 64 (4 * opened) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]
  cases server
  · simp [enabled, shift]
  · have lowBit : 4 * opened + 1 = (4 * opened) ||| 1 :=
      Nat.two_pow_add_eq_or_of_lt (i := 2) (by decide) opened
    change 1#64 ||| (BitVec.ofNat 64 opened <<< 2) = BitVec.ofNat 64 (4 * opened + 1)
    rw [shift, lowBit, BitVec.ofNat_or, BitVec.or_comm]

theorem idNotNone {opened : Nat} (bounded : opened < 2^60) (server : Bool) :
    BitVec.ofNat 64 (4 * opened + if server then 1 else 0) ≠ noID := by
  intro eq
  have h := congrArg BitVec.toNat eq
  have valid : 4 * opened + (if server then 1 else 0) < 2^64 := by
    cases server <;> simp <;> omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt valid] at h
  change 4 * opened + (if server then 1 else 0) = 18446744073709551615 at h
  cases server <;> simp_all <;> omega

end Quic.AssignIDs
