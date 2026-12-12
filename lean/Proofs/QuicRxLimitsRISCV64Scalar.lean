import Proofs.QuicRxLimitsRISCV64Walk

set_option maxHeartbeats 4500000
set_option maxRecDepth 17000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.RxLimits.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

@[simp] theorem below (a b : Word) : condition .BLTU a b = decide (a < b) := by
  simp [condition, zopz0zI_u, Sail.BitVec.toNatInt, BitVec.lt_def]

@[simp] theorem atLeast (a b : Word) : condition .BGEU a b = decide (b ≤ a) := by
  simp [condition, zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.le_def]

@[simp] theorem equal (a b : Word) : condition .BEQ a b = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  simp [condition, beq_iff_eq]

@[simp] theorem different (a b : Word) : condition .BNE a b = decide (b ≠ a) := by
  apply Bool.eq_iff_iff.mpr
  simp [condition, bne_iff_ne, ne_comm]

theorem leMatch (a b : Word) : (a ≤ b) = ¬ b < a := by
  apply propext
  change a.toNat ≤ b.toNat ↔ ¬ b.toNat < a.toNat
  omega

theorem shift_nonzero (a : Word) :
    (logicalShift a (62#6) ≠ 0) = (4611686018427387904#64 ≤ a) := by
  apply propext
  change (¬ (a >>> (62 : Nat) = 0#64)) ↔ (4611686018427387904#64 ≤ a)
  rw [← BitVec.toNat_inj (x := a >>> (62 : Nat))]
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [Nat.shiftRight_eq_div_pow]
  change (a.toNat / 4611686018427387904 ≠ 0) ↔ 4611686018427387904 ≤ a.toNat
  omega

theorem noFinal_max (a : Word) : ¬ noFinal < a := by
  change ¬ (18446744073709551615#64).toNat < a.toNat
  have h := a.isLt
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at *
  omega

theorem valid_end_ne_final (a : Word) (h : ¬ (4611686018427387904#64 : Word) ≤ a) :
    a ≠ noFinal := by
  intro eq
  subst a
  exact h (by decide)

@[simp] theorem memPut (t : RAMMachine) (r : Register) (v : RegisterType r) :
    (put t r v).mem = t.mem := rfl

@[simp] theorem pcSet (t : RAMMachine) (pc : Address) :
    (setPCs t pc).regs.get? .PC = some pc := read_put _ _ _

@[simp] theorem pcUpdate (t : RAMMachine) (q : Gpr) (v : Word) (pc : Address) :
    (update t q v pc).regs.get? .PC = some pc := read_put _ _ _

@[simp] theorem memUpdate (t : RAMMachine) (q : Gpr) (v : Word) (pc : Address) :
    (update t q v pc).mem = t.mem := by
  cases q <;> rfl

@[simp] theorem memSet (t : RAMMachine) (pc : Address) :
    (setPCs t pc).mem = t.mem := rfl

@[simp] theorem getUpdate (t : RAMMachine) (a b : Gpr) (v : Word) (pc : Address) :
    a.get (update t b v pc) = if a = b then some v else a.get t := by
  rw [update, Gpr.get_pc]
  by_cases same : a = b
  · subst b
    simp [Gpr.get_set]
  · simp [same, Gpr.get_set_other _ _ _ _ same, Gpr.get_next]

@[simp] theorem getSet (q : Gpr) (t : RAMMachine) (pc : Address) :
    q.get (setPCs t pc) = q.get t := by
  simp only [setPCs, Gpr.get_pc, Gpr.get_next]

@[simp] theorem regsPatch (t : RAMMachine) (a v : Address) :
    (patchWord t a v).regs = t.regs := rfl

@[simp] theorem gprPatch (t : RAMMachine) (a v : Address) (q : Gpr) :
    q.get (patchWord t a v) = q.get t := by cases q <;> rfl

theorem memPatch (t u : RAMMachine) (h : t.mem = u.mem) (a v : Address) :
    (patchWord t a v).mem = (patchWord u a v).mem := by
  unfold patchWord
  generalize List.range 8 = rows
  induction rows generalizing t u with
  | nil => exact h
  | cons j js ih =>
    simp only [List.foldl_cons]
    apply ih
    simp only [patchRAM, h]

@[simp] theorem patchPutMem (t : RAMMachine) (r : Register) (v : RegisterType r) (a data : Address) :
    (patchWord (put t r v) a data).mem = (patchWord t a data).mem :=
  memPatch _ _ rfl _ _

theorem patchPut (t : RAMMachine) (r : Register) (v : RegisterType r) (a data : Address) :
    patchWord (put t r v) a data = put (patchWord t a data) r v := rfl

theorem patchUpdate (t : RAMMachine) (r : Gpr) (v : Word) (pc a data : Address) :
    patchWord (update t r v pc) a data = update (patchWord t a data) r v pc := by
  cases r <;> rfl

theorem patchSetPCs (t : RAMMachine) (pc a data : Address) :
    patchWord (setPCs t pc) a data = setPCs (patchWord t a data) pc := rfl

end Quic.RxLimits.RISCV64
