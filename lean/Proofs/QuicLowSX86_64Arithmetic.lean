import Proofs.QuicLowSX86_64Steps
import Proofs.QuicLowSBytes

namespace Quic.LowS.X86_64
open X86
open Quic.Baseline (Address)

private theorem allBits (a : Address) : a &&& 0xffffffffffffffff#64 = a :=
  BitVec.and_allOnes

@[simp] theorem subtractionResult (a b : Address) :
    Flags.subResult .q a b = diff a b false := by
  simp [Flags.subResult, diff, Value.trunc, Size.mask, allBits]

@[simp] theorem subtractionCarry (a b : Address) (f : Flags) :
    (Flags.sub .q a b f).cf = borrow a b false := by
  simp [Flags.sub, Flags.subCF, Value.uval, Value.trunc, Size.mask, allBits, borrow]

@[simp] theorem sbbResult64 (a b : Address) (c : Bool) :
    Flags.sbbResult .q a b c = diff a b c := by
  cases c <;> simp [Flags.sbbResult, Flags.carryVal, diff, Value.trunc, Size.mask, allBits]

@[simp] theorem sbbCarry64 (a b : Address) (c : Bool) (f : Flags) :
    (Flags.sbb .q a b c f).cf = borrow a b c := by
  cases c <;> simp [Flags.sbb, Flags.sbbCF, Value.uval, Value.trunc, Size.mask, allBits, borrow]

@[simp] theorem cmpB (s : Cpu) (a b : Address) : Cc.b.eval (cmp s a b).flags = decide (a < b) := by
  simp [Cc.eval, cmp, borrow, BitVec.lt_def]

private theorem cmpZero (s : Cpu) (a b : Address) :
    (cmp s a b).flags.zf = decide (a = b) := by
  simp [cmp, Flags.sub, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, allBits,
    diff]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

@[simp] theorem cmpA (s : Cpu) (a b : Address) : Cc.a.eval (cmp s a b).flags = decide (b < a) := by
  change (!Cc.b.eval (cmp s a b).flags && !(cmp s a b).flags.zf) = _
  rw [cmpB, cmpZero]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    BitVec.lt_def, ← BitVec.toNat_inj]
  omega

@[simp] theorem cmpBE (s : Cpu) (a b : Address) : Cc.be.eval (cmp s a b).flags = a.ule b := by
  have opposite (f : Flags) : Cc.be.eval f = !Cc.a.eval f := by
    simp [Cc.eval, Bool.not_and]
  rw [opposite, cmpA]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, BitVec.lt_def, BitVec.ule_iff_toNat_le]
  omega

@[simp] theorem logicZero (s : Cpu) (a : Address) :
    Cc.e.eval (logical s .q a).flags = decide (a = 0) := by
  simp [Cc.eval, logical, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask,
    allBits]
  apply Bool.eq_iff_iff.mpr
  simp

end Quic.LowS.X86_64
