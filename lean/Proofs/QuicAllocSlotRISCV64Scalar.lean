import Proofs.QuicAllocSlotRISCV64Fetch
import Proofs.RISCV64StableRAM

noncomputable section
namespace Quic.AllocSlot.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Put24.Contract (Load)

abbrev r : BitVec 5 → regidx := .Regidx

def xreg : Nat → Register
  | 5 => .x5
  | 6 => .x6
  | 10 => .x10
  | 11 => .x11
  | 12 => .x12
  | 13 => .x13
  | _ => .x1

private theorem xreg_word (n : Nat) : RegisterType (xreg n) = Address := by
  unfold xreg
  split <;> rfl

def word (n : Nat) (v : Address) : RegisterType (xreg n) := cast (xreg_word n).symm v

set_option linter.unusedSimpArgs false

theorem xreg_scratch {n : Nat} (target : n = 5 ∨ n = 6 ∨ n = 10 ∨ n = 11 ∨ n = 12) :
    ScratchRegister (xreg n) := by
  rcases target with rfl | rfl | rfl | rfl | rfl <;> simp [xreg, ScratchRegister]

theorem xregRead (s : RAMMachine) (n : Nat)
    (known : n = 1 ∨ n = 5 ∨ n = 6 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13)
    (v : Address) (h : s.regs.get? (xreg n) = some (word n v)) :
    (rX_bits (r (BitVec.ofNat 5 n))).run s = .ok v s := by
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg]; exact run_read _ _ _ h)

theorem xregWrite (s : RAMMachine) (n : Nat)
    (known : n = 5 ∨ n = 6 ∨ n = 10 ∨ n = 11 ∨ n = 12)
    (v : Address) :
    (wX_bits (r (BitVec.ofNat 5 n)) v).run s = .ok () (put s (xreg n) (word n v)) := by
  rcases known with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem addi (s : RAMMachine) (imm : BitVec 12) (rs : regidx) (rd : Nat) (v : Address)
    (known : rd = 5 ∨ rd = 6 ∨ rd = 10 ∨ rd = 11 ∨ rd = 12)
    (source : (rX_bits rs).run s = .ok v s) :
    (execute_ITYPE imm rs (r (BitVec.ofNat 5 rd)) .ADDI).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (v + sign_extend (m := 64) imm))) := by
  simp only [execute_ITYPE, run_bind, source, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem addiw (s : RAMMachine) (v : Address)
    (source : (rX_bits (r 6)).run s = .ok v s) :
    (execute_ADDIW 1 (r 6) (r 6)).run s =
      .ok (.Retire_Success ()) (put s .x6 (BitVec.signExtend 64 ((v+1).truncate 32))) := by
  simp only [execute_ADDIW, run_bind, source, run_pure]
  rfl

theorem addReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : rd = 5 ∨ rd = 6 ∨ rd = 10 ∨ rd = 11 ∨ rd = 12)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .ADD).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (x+y))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem subReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : rd = 5 ∨ rd = 6 ∨ rd = 10 ∨ rd = 11 ∨ rd = 12)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .SUB).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (x-y))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem branchEq (s : RAMMachine) (pc : Address) (imm : BitVec 13) (src : regidx)
    (v : Address) (atPC : s.regs.get? .PC = some pc)
    (source : (rX_bits src).run s = .ok v s)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm (r 0) src .BEQ).run s =
      .ok (.Retire_Success ()) (if v = 0#64 then put s .nextPC (pc+sign_extend (m := 64) imm) else s) := by
  have jump := permit_jump s _ aligned compressed
  have zero : (rX_bits (r 0)).run s = .ok 0 s := rfl
  simp only [execute_BTYPE, run_bind, source, zero, run_pure, run_read s .PC pc atPC, jump]
  by_cases h : v = 0#64 <;> simp [h, run_bind, run_pure, run_read s .PC pc atPC, jump, RETIRE_SUCCESS]

theorem branchNe (s : RAMMachine) (pc : Address) (imm : BitVec 13) (src : regidx)
    (v : Address) (atPC : s.regs.get? .PC = some pc)
    (source : (rX_bits src).run s = .ok v s)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm (r 0) src .BNE).run s =
      .ok (.Retire_Success ()) (if v = 0#64 then s else put s .nextPC (pc+sign_extend (m := 64) imm)) := by
  have jump := permit_jump s _ aligned compressed
  have zero : (rX_bits (r 0)).run s = .ok 0 s := rfl
  simp only [execute_BTYPE, run_bind, source, zero, run_pure, run_read s .PC pc atPC, jump]
  by_cases h : v = 0#64 <;> simp [h, run_bind, run_pure, run_read s .PC pc atPC, jump, RETIRE_SUCCESS]

theorem jump (s : RAMMachine) (pc next : Address) (imm : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL imm (r 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC (pc+sign_extend (m := 64) imm)) := by
  have edge := permit_jump s _ aligned compressed
  have zeroWrite (q : RAMMachine) : (wX_bits (r 0) next).run q = .ok () q := rfl
  simp only [execute_JAL, run_bind, run_pure, run_read _ .PC _ atPC,
    show (get_next_pc ()).run s = .ok next s from run_read _ .nextPC _ atNext, edge, zeroWrite]

theorem steps_append {base : Address} {s u t : RAMMachine} {xs ys : List Event}
    (a : Steps base xs s u) (b : Steps base ys u t) : Steps base (xs++ys) s t := by
  induction a with
  | nil => exact b
  | next site pc ran _ ih => exact .next site pc ran (ih b)

end Quic.AllocSlot.RISCV64
