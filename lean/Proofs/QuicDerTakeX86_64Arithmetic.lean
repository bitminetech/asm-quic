import Proofs.QuicDerTakeX86_64Steps

namespace Quic.DerTake.X86_64
open X86
open Quic.Baseline (Address)

private theorem qMask (a : Address) : a &&& 18446744073709551615#64 = a :=
  BitVec.and_allOnes

@[simp] theorem compareExpectedTag (a b : Address) (f : Flags) :
    Cc.ne.eval (Flags.sub .q a b f) = decide (a.toNat ≠ b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval, Flags.sub, Flags.subResult, Flags.fromResult, Value.isZero,
    Value.trunc, Size.mask, qMask, ← BitVec.toNat_inj]
  have ha := a.isLt
  have hb := b.isLt
  omega

@[simp] theorem compareBelow (a b : Address) (f : Flags) :
    Cc.b.eval (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, Value.uval, Value.trunc, Size.mask, qMask]

@[simp] theorem compareAbove (a b : Address) (f : Flags) :
    Cc.a.eval (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval, Flags.sub, Flags.subCF, Flags.subResult, Flags.fromResult,
    Value.isZero, Value.uval, Value.trunc, Size.mask, qMask]
  bv_omega

@[simp] theorem byteDword (a : BitVec 8) : dword (a.setWidth 64) = a.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [dword, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [Nat.and_two_pow_sub_one_eq_mod (n := 32)]
  have hi := a.isLt
  simp only [BitVec.toNat_setWidth, Nat.reducePow]
  omega

@[simp] theorem compareBelowByte (a : BitVec 8) (f : Flags) :
    Cc.b.eval (Flags.sub .d (a.setWidth 64) (128#64) f) = decide (a.toNat < 128) := by
  have hi := a.isLt
  have n : (a.setWidth 64).toNat = a.toNat := by
    simp only [BitVec.toNat_setWidth, Nat.reducePow]
    omega
  simp [Cc.eval, Flags.sub, Flags.subCF, Value.uval, Value.trunc, Size.mask, n]
  rw [Nat.and_two_pow_sub_one_eq_mod (n := 32)]
  omega

private theorem zeroDword (a : Address) (af : Bool) (f : Flags) :
    Cc.e.eval (Flags.logic .d a af f) = (dword a == 0) := by
  simp [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, dword]

@[simp] theorem testByte (a : BitVec 8) (af : Bool) (f : Flags) :
    Cc.e.eval (Flags.logic .d (a.setWidth 64) af f) = decide (a.toNat = 0) := by
  have n : (a.setWidth 64).toNat = a.toNat := by
    rw [BitVec.toNat_setWidth]
    have := a.isLt
    omega
  apply Bool.eq_iff_iff.mpr
  simp only [zeroDword, byteDword, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, n]
  rfl

@[simp] theorem compareOne (a : BitVec 8) (f : Flags) :
    Cc.e.eval (Flags.sub .d (a.setWidth 64) (129#64) f) = decide (a.toNat = 129) := by
  change (_ == 0) = _
  simp only [Flags.subResult, Value.trunc, Size.mask]
  cases a
  decide +revert +kernel

@[simp] theorem compareTwo (a : BitVec 8) (f : Flags) :
    Cc.ne.eval (Flags.sub .d (a.setWidth 64) (130#64) f) = decide (a.toNat ≠ 130) := by
  change (!(_ == 0)) = _
  simp only [Flags.subResult, Value.trunc, Size.mask]
  cases a
  decide +revert +kernel

@[simp] theorem compareTag (a : BitVec 8) (f : Flags) :
    Cc.e.eval (Flags.sub .d (dword (a.setWidth 64 &&& 31#64)) (31#64) f) =
      decide (a.toNat % 32 = 31) := by
  change (_ == 0) = _
  simp only [Flags.subResult, Value.trunc, Size.mask, dword]
  cases a
  decide +revert +kernel

@[simp] theorem compareTagMask (a : BitVec 8) (f : Flags) :
    Cc.e.eval (Flags.sub .d (a.setWidth 64 &&& 31#64 &&& 4294967295#64) (31#64) f) =
      decide (a.toNat % 32 = 31) :=
  compareTag a f

private theorem wordNat (a : BitVec 8) : (a.setWidth 64).toNat = a.toNat := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by have := a.isLt; omega)

@[simp] theorem shiftedByte (a : BitVec 8) :
    dword (a.setWidth 64 <<< 8) = a.setWidth 64 <<< 8 := by
  apply BitVec.eq_of_toNat_eq
  have bound := a.isLt
  simp only [dword, BitVec.toNat_and, BitVec.toNat_shiftLeft, wordNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod]
  rw [Nat.and_two_pow_sub_one_eq_mod (n := 32)]
  omega

@[simp] theorem packedLength (hi lo : BitVec 8) :
    dword ((hi.setWidth 64 <<< 8) ||| lo.setWidth 64) =
      256#64 * hi.setWidth 64 + lo.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have hiBound := hi.isLt
  have loBound := lo.isLt
  simp only [dword, BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_add,
    BitVec.toNat_mul, BitVec.toNat_ofNat, wordNat, Nat.reducePow, Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (by simp [Nat.shiftLeft_eq]; omega : hi.toNat <<< 8 < 18446744073709551616),
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega : lo.toNat < 2^8), Nat.shiftLeft_eq,
    Nat.and_two_pow_sub_one_eq_mod (n := 32)]
  omega

end Quic.DerTake.X86_64
