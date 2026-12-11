import Proofs.QuicDerDigitsReference
import Std.Tactic.BVDecide

namespace Quic.DerDigits

abbrev Word := BitVec 64

def digitWord (b : BitVec 8) : Word := b.zeroExtend 64 - 48

theorem digit_test (b : BitVec 8) :
    (digitWord b).toNat ≤ 9 ↔ 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  have h := b.isLt
  simp [digitWord, BitVec.zeroExtend, BitVec.toNat_sub, BitVec.toNat_setWidth]
  omega

theorem digit_value (b : BitVec 8) (h : 48 ≤ b.toNat) :
    digitWord b = BitVec.ofNat 64 (b.toNat - 48) := by
  apply BitVec.eq_of_toNat_eq
  simp [digitWord, BitVec.zeroExtend, BitVec.toNat_sub, BitVec.toNat_setWidth]
  have hb := b.isLt
  omega

theorem decimal_step (n : Nat) (b : BitVec 8) (h : 48 ≤ b.toNat) :
    BitVec.ofNat 64 n * 10 + digitWord b =
      BitVec.ofNat 64 (n * 10 + (b.toNat - 48)) := by
  rw [digit_value b h, BitVec.ofNat_add, BitVec.ofNat_mul]
  rfl

theorem doubleFive (a b : Word) :
    b + ((a + a * 4) * 2) = a * 10 + b := by
  rw [show a + a * 4 = a * 5 by
    calc
      a + a * 4 = a * 1 + a * 4 := by simp
      _ = a * (1 + 4) := BitVec.mul_add.symm
      _ = a * 5 := rfl]
  rw [BitVec.mul_assoc, BitVec.add_comm b]
  rfl

end Quic.DerDigits
