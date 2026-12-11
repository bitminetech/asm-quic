import Proofs.QuicCrxTouchesRISCV64Control

noncomputable section
namespace Quic.CrxTouches.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

inductive Arg where
  | a0 | a1 | a2 | a3 | a4 | a5 | a6 | a7
  deriving DecidableEq

def Arg.index : Arg → BitVec 5
  | .a0 => 10 | .a1 => 11 | .a2 => 12 | .a3 => 13
  | .a4 => 14 | .a5 => 15 | .a6 => 16 | .a7 => 17

def Arg.reg : Arg → Register
  | .a0 => .x10 | .a1 => .x11 | .a2 => .x12 | .a3 => .x13
  | .a4 => .x14 | .a5 => .x15 | .a6 => .x16 | .a7 => .x17

theorem Arg.width (arg : Arg) : RegisterType arg.reg = Address := by cases arg <;> rfl

def Arg.has (m : RAMMachine) (arg : Arg) (v : Address) : Prop :=
  m.regs.get? arg.reg = some (cast arg.width.symm v)

def Arg.put (m : RAMMachine) (arg : Arg) (v : Address) : RAMMachine :=
  Quic.RISCV64.LinuxRAM.put m arg.reg (cast arg.width.symm v)

theorem Arg.read (m : RAMMachine) (arg : Arg) (v : Address) (h : arg.has m v) :
    (rX_bits (r arg.index)).run m = .ok v m := by
  have reg := run_read m arg.reg (cast arg.width.symm v) h
  cases arg <;> simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, Arg.index, Arg.reg,
    ] at reg ⊢ <;> rw [reg] <;> rfl

theorem Arg.write (m : RAMMachine) (arg : Arg) (v : Address) :
    (wX_bits (r arg.index) v).run m = .ok () (arg.put m v) := by
  cases arg <;> rfl

theorem Arg.put_has (m : RAMMachine) (arg : Arg) (v : Address) :
    arg.has (arg.put m v) v := read_put _ _ _

theorem Arg.reg_injective {a b : Arg} (eq : a.reg = b.reg) : a = b := by
  cases a <;> cases b <;> simp_all [Arg.reg]

theorem Arg.put_other {a b : Arg} (m : RAMMachine) (v w : Address)
    (neq : a ≠ b) (h : b.has m w) : b.has (a.put m v) w := by
  exact (read_put_other _ _ _ _ (fun e => neq (Arg.reg_injective e.symm))).trans h

theorem Arg.unchanged (m : RAMMachine) (arg : Arg) (v : Address)
    (reg : Register) (value : RegisterType reg) (neq : reg ≠ arg.reg)
    (h : m.regs.get? reg = some value) : (arg.put m v).regs.get? reg = some value :=
  (read_put_other _ _ _ _ neq).trans h

theorem Arg.afterPC (m : RAMMachine) (pc : Address) (a : Arg) (v : Address) (h : a.has m v) :
    a.has (Quic.RISCV64.LinuxRAM.put m .PC pc) v := by
  exact (read_put_other _ _ _ _ (by cases a <;> decide)).trans h

theorem Arg.afterNext (m : RAMMachine) (pc : Address) (a : Arg) (v : Address) (h : a.has m v) :
    a.has (Quic.RISCV64.LinuxRAM.put m .nextPC pc) v := by
  exact (read_put_other _ _ _ _ (by cases a <;> decide)).trans h

end Quic.CrxTouches.RISCV64
