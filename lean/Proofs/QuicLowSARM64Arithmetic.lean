import Proofs.QuicLowSARM64Steps

namespace Quic.LowS.ARM64
open Arm64

theorem subResult (x y : Word) (b : Bool) :
    (AddWithCarry64 x (~~~y) (!b)).1 = diff x y b := by
  have hx := x.isLt
  have hy := y.isLt
  apply BitVec.eq_of_toNat_eq
  cases b <;>
    simp [AddWithCarry64, diff, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
      BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_not] <;> omega

theorem subCarry (x y : Word) (b : Bool) :
    (AddWithCarry64 x (~~~y) (!b)).2.c = !(borrow x y b) := by
  have hx := x.isLt
  have hy := y.isLt
  cases b
  · let sum := 1#65 + ((~~~y).setWidth 65 + x.setWidth 65)
    have sumNat : sum.toNat = 2^64 - y.toNat + x.toNat := by
      simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
      omega
    change sum.msb = _
    rw [BitVec.msb_eq_decide, sumNat]
    unfold borrow
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Bool.toNat_false]
    omega
  · let sum := 0#65 + ((~~~y).setWidth 65 + x.setWidth 65)
    have sumNat : sum.toNat = 2^64 - 1 - y.toNat + x.toNat := by
      simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
      omega
    change sum.msb = _
    rw [BitVec.msb_eq_decide, sumNat]
    unfold borrow
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Bool.toNat_true]
    omega

@[simp] theorem cc64 (a b : Word) :
    ConditionHolds .CC (compare64 a b) = decide (a < b) := by
  have h := subCarry a b false
  change (compare64 a b).c = !(borrow a b false) at h
  change (!(compare64 a b).c) = _
  rw [h, Bool.not_not]
  simp [borrow, BitVec.lt_def]

@[simp] theorem hi64 (a b : Word) :
    ConditionHolds .HI (compare64 a b) = decide (b < a) := by
  have c := subCarry a b false
  change (compare64 a b).c = !(borrow a b false) at c
  have z : (compare64 a b).z = decide (a = b) := by
    have r := subResult a b false
    change (compare64 a b).z = _
    unfold compare64
    change ((AddWithCarry64 a (~~~b) true).1 == 0) = _
    change (AddWithCarry64 a (~~~b) true).1 = diff a b false at r
    rw [r]
    unfold diff
    simp only [Bool.toNat_false]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    bv_omega
  change ((compare64 a b).c && !(compare64 a b).z) = _
  rw [c, z]
  apply Bool.eq_iff_iff.mpr
  simp only [borrow, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, Bool.toNat_false, ← BitVec.toNat_inj, BitVec.lt_def]
  omega

@[simp] theorem ls64 (a b : Word) :
    ConditionHolds .LS (compare64 a b) = a.ule b := by
  change (!ConditionHolds .HI (compare64 a b)) = _
  rw [hi64]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, BitVec.lt_def, BitVec.ule_iff_toNat_le]
  omega

end Quic.LowS.ARM64
