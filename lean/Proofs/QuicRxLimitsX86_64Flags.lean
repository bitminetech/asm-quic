import Proofs.QuicRxLimitsX86_64Steps

namespace Quic.RxLimits.X86_64

open X86

private theorem allOnes (a : Word) : a &&& 18446744073709551615#64 = a := BitVec.and_allOnes

private theorem andDecide (p q : Prop) [Decidable p] [Decidable q] :
    (decide p && decide q) = decide (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private theorem orDecide (p q : Prop) [Decidable p] [Decidable q] :
    (decide p || decide q) = decide (p ∨ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private theorem sub_eq (a b : Word) (f : Flags) :
    (Flags.sub .q a b f).zf = decide (a = b) := by
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc,
    Size.mask, allOnes]
  by_cases h : a = b
  · simp [h]
  · simp [h]
    intro z
    apply h
    bv_omega

private theorem sub_carry (a b : Word) (f : Flags) :
    (Flags.sub .q a b f).cf = decide (a < b) := by
  simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval, BitVec.lt_def]

@[simp] theorem cmp_ae (a b : Word) (f : Flags) :
    Cc.ae.eval (Flags.sub .q a b f) = decide (b ≤ a) := by
  simp only [Cc.eval, sub_carry, ← decide_not]
  congr 1
  apply propext
  change ¬ a.toNat < b.toNat ↔ b.toNat ≤ a.toNat
  omega

@[simp] theorem cmp_b (a b : Word) (f : Flags) :
    Cc.b.eval (Flags.sub .q a b f) = decide (a < b) := sub_carry a b f

@[simp] theorem cmp_a (a b : Word) (f : Flags) :
    Cc.a.eval (Flags.sub .q a b f) = decide (b < a) := by
  simp only [Cc.eval, sub_carry, sub_eq, ← decide_not, andDecide]
  congr 1
  apply propext
  change (¬ a.toNat < b.toNat ∧ ¬ a = b) ↔ b.toNat < a.toNat
  rw [← BitVec.toNat_inj]
  omega

@[simp] theorem cmp_be (a b : Word) (f : Flags) :
    Cc.be.eval (Flags.sub .q a b f) = decide (a ≤ b) := by
  simp only [Cc.eval, sub_carry, sub_eq, orDecide]
  congr 1
  apply propext
  change (a.toNat < b.toNat ∨ a = b) ↔ a.toNat ≤ b.toNat
  rw [← BitVec.toNat_inj]
  omega

@[simp] theorem cmp_e (a b : Word) (f : Flags) :
    Cc.e.eval (Flags.sub .q a b f) = decide (a = b) := sub_eq a b f

@[simp] theorem cmp_ne (a b : Word) (f : Flags) :
    Cc.ne.eval (Flags.sub .q a b f) = decide (b ≠ a) := by
  simp only [Cc.eval, sub_eq, ne_comm (a := b), decide_not]

@[simp] theorem logic_e (a : Word) (u : Bool) (f : Flags) :
    Cc.e.eval (Flags.logic .q a u f) = decide (a = 0) := by
  simp [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc,
    Size.mask, allOnes]
  by_cases h : a = 0#64
  · rw [h]
    rfl
  · simp only [h, decide_false, Bool.eq_false_iff]
    exact fun e => h (beq_iff_eq.mp e)

@[simp] theorem add_b (a b : Word) (f : Flags) :
    Cc.b.eval (Flags.add .q a b f) = decide (b + a < b) := by
  simp [Cc.eval, Flags.add, Flags.addCF, Value.uval, Size.bits, Value.trunc, Size.mask, allOnes]
  change (a.toNat + b.toNat ≥ 2^64) ↔ (b + a).toNat < b.toNat
  rw [BitVec.toNat_add]
  have ha := a.isLt
  have hb := b.isLt
  by_cases wrap : 2 ^ 64 ≤ a.toNat + b.toNat
  · rw [Nat.mod_eq_sub_mod (by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

end Quic.RxLimits.X86_64
