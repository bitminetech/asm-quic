import Proofs.QuicPbKeyARM64Steps
import Std.Tactic.BVDecide

namespace Quic.PbKey.ARM64
open Arm64

@[simp] theorem cc64 (a b : BitVec 64) :
    ConditionHolds .CC (compare64 a b) = decide (a.toNat < b.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change (!sum.msb) = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

@[simp] theorem cc32 (a b : BitVec 32) :
    ConditionHolds .CC (compare32 a b) = decide (a.toNat < b.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#33 + ((~~~b).setWidth 33 + a.setWidth 33)
  have sumNat : sum.toNat = 2^32 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change (!sum.msb) = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

@[simp] theorem eq32 (a b : BitVec 32) :
    ConditionHolds .EQ (compare32 a b) = decide (a.toNat = b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [ConditionHolds, compare32, AddWithCarry32, ← BitVec.toNat_inj]
  have aMax := a.isLt
  have bMax := b.isLt
  omega

@[simp] theorem ne32 (a b : BitVec 32) :
    ConditionHolds .NE (compare32 a b) = decide (a.toNat ≠ b.toNat) := by
  change (!ConditionHolds .EQ (compare32 a b)) = _
  rw [eq32]
  by_cases h : a.toNat = b.toNat <;> simp [h]

@[simp] theorem ne64 (a b : BitVec 64) :
    ConditionHolds .NE (compare64 a b) = decide (a.toNat ≠ b.toNat) := by
  change (!(compare64 a b).z) = _
  have zero : (compare64 a b).z = decide (a.toNat = b.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp [compare64, AddWithCarry64, ← BitVec.toNat_inj]
    have aMax := a.isLt
    have bMax := b.isLt
    omega
  rw [zero]
  by_cases h : a.toNat = b.toNat <;> simp [h]

@[simp] theorem cs32 (a b : BitVec 32) :
    ConditionHolds .CS (compare32 a b) = !decide (a.toNat < b.toNat) := by
  have h := cc32 a b
  change (!(compare32 a b).c) = _ at h
  change (compare32 a b).c = _
  rw [← h]
  simp

end Quic.PbKey.ARM64
