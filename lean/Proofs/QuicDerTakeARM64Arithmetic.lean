import Proofs.QuicDerTakeARM64Steps
import Std.Tactic.BVDecide

namespace Quic.DerTake.ARM64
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

@[simp] theorem hi64 (a b : BitVec 64) :
    ConditionHolds .HI (compare64 a b) = decide (b.toNat < a.toNat) := by
  have carry : (compare64 a b).c = decide (b.toNat ≤ a.toNat) := by
    have h := cc64 a b
    change (!(compare64 a b).c) = _ at h
    by_cases hc : a.toNat < b.toNat
    · simp [hc] at h
      simpa [Nat.not_le.mpr hc] using h
    · simp [hc] at h
      simpa [Nat.le_of_not_gt hc] using h
  have zero : (compare64 a b).z = decide (a.toNat = b.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp [compare64, AddWithCarry64, ← BitVec.toNat_inj]
    have aMax := a.isLt
    have bMax := b.isLt
    omega
  change ((compare64 a b).c && !(compare64 a b).z) = _
  rw [carry, zero]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

@[simp] theorem maskTag (a : BitVec 8) :
    ((a.setWidth 32) &&& 31#32).toNat = a.toNat % 32 := by
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have h := a.isLt
  rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2^32)]
  exact Nat.and_two_pow_sub_one_eq_mod _ 5

theorem longLength (hi lo : BitVec 8) :
    ((lo.setWidth 32 ||| (hi.setWidth 32 <<< 8)).setWidth 64) =
      256#64 * hi.setWidth 64 + lo.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have hiBound := hi.isLt
  have loBound := lo.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  simp only [Nat.reducePow, Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (by omega : hi.toNat < 4294967296),
    Nat.mod_eq_of_lt (by omega : lo.toNat < 4294967296),
    Nat.mod_eq_of_lt (by omega : hi.toNat * 256 < 4294967296),
    Nat.or_comm]
  have packed : (hi.toNat * 256 ||| lo.toNat) = hi.toNat * 256 + lo.toNat := by
    simpa [Nat.shiftLeft_eq] using
      (Nat.shiftLeft_add_eq_or_of_lt (by omega : lo.toNat < 2^8) (a := hi.toNat)).symm
  rw [packed]
  omega

end Quic.DerTake.ARM64
