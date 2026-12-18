import Proofs.QuicDerTimeYearValue

namespace Quic.DerTime.Registered
open Quic.Baseline EthLib.Networking.Libp2p.Tls

def dayWord (x : Input) (n : Nat) := BitVec.ofNat 64
  (monthDays (yearWord x n).toNat (value x n 1).toNat)

theorem dayWord_nat (x : Input) (n : Nat) :
    (dayWord x n).toNat = monthDays (yearWord x n).toNat (value x n 1).toNat := by
  unfold dayWord
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (lastDay _ _) (by decide))]

theorem inMonth (m : Address) (h : ¬ 11 < (m-1#64).toNat) :
    1 ≤ m.toNat ∧ m.toNat ≤ 12 := by bv_omega

def selectYear (y : Address) := if y % 100#64 = 0#64 then y / 100#64 else y

theorem selectYear_value (y : Address) : (selectYear y).toNat = febTest y.toNat := by
  have eq : y % 100#64 = 0#64 ↔ y.toNat % 100 = 0 := by
    rw [←BitVec.toNat_inj,BitVec.toNat_umod]
    rfl
  unfold selectYear febTest
  simp only [eq]
  split
  · rw [BitVec.toNat_udiv];rfl
  · rfl

theorem modFour (v : Address) : (v &&& 3#64) = 0#64 ↔ v.toNat % 4 = 0 := by
  rw [←BitVec.toNat_inj,BitVec.toNat_and,show (3#64).toNat = 2^2-1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  rfl

theorem february (y : Address) :
    (if (selectYear y &&& 3#64) = 0#64 then 1#64 else 0#64) + 28 =
      BitVec.ofNat 64 (monthDays y.toNat 2) := by
  simp only [modFour,selectYear_value,←leap_test]
  unfold monthDays
  split
  next => rw [if_pos rfl];rfl
  next => rw [if_pos rfl];rfl

theorem remainder (x y : Address) : x - x / y * y = x % y := by
  have b := congrArg (BitVec.ofNat 64) (Nat.mod_add_div x.toNat y.toNat)
  rw [BitVec.ofNat_add,BitVec.ofNat_mul,←BitVec.toNat_udiv,←BitVec.toNat_umod] at b
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at b
  rw [BitVec.mul_comm]
  calc
    _ = x % y + y * (x / y) - y * (x / y) := congrArg (· - y * (x / y)) b.symm
    _ = x % y := by exact (show ∀ a b : Address, a + b - b = a from by intros;bv_omega) _ _

end Quic.DerTime.Registered
