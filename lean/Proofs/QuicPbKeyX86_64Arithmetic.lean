import Proofs.QuicPbKeyX86_64Steps

namespace Quic.PbKey.X86_64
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

@[simp] theorem compareHighByte (a : BitVec 8) (f : Flags) :
    Cc.ae.eval (Flags.sub .d (a.setWidth 64) (128#64) f) = !decide (a.toNat < 128) := by
  change (!Cc.b.eval (Flags.sub .d (a.setWidth 64) (128#64) f)) = _
  rw [compareBelowByte]

@[simp] theorem compareTypeTag (a : BitVec 8) (f : Flags) :
    Cc.ne.eval (Flags.sub .d (a.setWidth 64) (8#64) f) = decide (a.toNat ≠ 8) := by
  change (!(_ == 0)) = _
  simp only [Flags.subResult, Value.trunc, Size.mask]
  cases a
  decide +revert +kernel

@[simp] theorem compareDataTag (a : BitVec 8) (f : Flags) :
    Cc.ne.eval (Flags.sub .d (a.setWidth 64) (18#64) f) = decide (a.toNat ≠ 18) := by
  change (!(_ == 0)) = _
  simp only [Flags.subResult, Value.trunc, Size.mask]
  cases a
  decide +revert +kernel

end Quic.PbKey.X86_64
