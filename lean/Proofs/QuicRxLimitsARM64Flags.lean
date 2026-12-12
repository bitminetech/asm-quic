import Proofs.QuicRxLimitsARM64Steps
import Proofs.QuicRxLimitsArithmetic

namespace Quic.RxLimits.ARM64

open Arm64

private theorem compareZero (a b : Word) :
    (AddWithCarry64 a (~~~b) true).2.z = (a == b) := by
  have left := a.isLt
  have right := b.isLt
  apply Bool.eq_iff_iff.mpr
  simp only [AddWithCarry64, beq_iff_eq, if_true]
  simp only [← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat, BitVec.toNat_not,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65)]
  have upper : 2 ^ 65 = 36893488147419103232 := rfl
  have lower : 2 ^ 64 = 18446744073709551616 := rfl
  rw [upper, lower] at *
  omega

private theorem comparisonCarry (a b : Word) :
    (AddWithCarry64 a (~~~b) true).2.c = decide (b.toNat ≤ a.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private theorem unsignedHi (left right : Word) :
    ConditionHolds .HI (AddWithCarry64 left (~~~right) true).2 =
      decide (right.toNat < left.toNat) := by
  change ((AddWithCarry64 left (~~~right) true).2.c &&
    !(AddWithCarry64 left (~~~right) true).2.z) = _
  rw [comparisonCarry, compareZero]
  have equiv : (left == right) = decide (left.toNat = right.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp [BitVec.toNat_inj]
  rw [equiv]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

private theorem carry (a b : Word) :
    (AddWithCarry64 a b false).2.c = decide ((a+b).toNat < b.toNat) := by
  let sum := 0#65 + (b.setWidth 65 + a.setWidth 65)
  have maxA := a.isLt
  have maxB := b.isLt
  have sumNat : sum.toNat = a.toNat + b.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat, BitVec.toNat_add]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private theorem addResult (a b : Word) : (AddWithCarry64 a b false).1 = a+b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  simp [BitVec.setWidth_add, BitVec.add_comm]

private theorem addZero (a : Word) :
    (AddWithCarry64 a 1 false).2.z = decide (a = -1) := by
  change (((AddWithCarry64 a 1 false).1) == 0) = _
  rw [addResult]
  have equivalent : a + 1 = 0 ↔ a = -1 := by constructor <;> intro h <;> bv_omega
  apply Bool.eq_iff_iff.mpr
  simpa using equivalent

@[simp] theorem cmp_cs (a b : Word) :
    ConditionHolds .CS (compare a b) = decide (b ≤ a) :=
  comparisonCarry a b

@[simp] theorem cmp_cc (a b : Word) :
    ConditionHolds .CC (compare a b) = decide (a < b) := by
  change (!(compare a b).c) = _
  rw [compare, comparisonCarry, ← decide_not]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  change ¬ b.toNat ≤ a.toNat ↔ a.toNat < b.toNat
  omega

@[simp] theorem cmp_hi (a b : Word) :
    ConditionHolds .HI (compare a b) = decide (b < a) :=
  unsignedHi a b

@[simp] theorem cmp_ls (a b : Word) :
    ConditionHolds .LS (compare a b) = decide (a ≤ b) := by
  change (!(ConditionHolds .HI (compare a b))) = _
  rw [cmp_hi, ← decide_not]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  change ¬ b.toNat < a.toNat ↔ a.toNat ≤ b.toNat
  omega

@[simp] theorem cmp_ne (a b : Word) :
    ConditionHolds .NE (compare a b) = decide (a ≠ b) := by
  simp only [ConditionHolds, compare, compareZero]
  by_cases h : a = b <;> simp [h]

@[simp] theorem cmn_eq (a : Word) :
    ConditionHolds .EQ (AddWithCarry64 a 1 false).2 = decide (a = noFinal) :=
  addZero a

@[simp] theorem sum_cs (a b : Word) :
    ConditionHolds .CS (AddWithCarry64 a b false).2 = decide (a+b < b) :=
  carry a b

end Quic.RxLimits.ARM64
