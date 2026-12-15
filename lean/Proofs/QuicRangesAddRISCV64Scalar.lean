import Proofs.QuicRangesAddRISCV64Memory

noncomputable section

namespace Quic.RangesAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Obs)

inductive ScratchGPR
  | t0
  | a0
  | a1
  | a2
  | a3
  | a4
  | a5
  | a6
  | a7
  deriving DecidableEq

def ScratchGPR.reg : ScratchGPR → Register
  | .t0 => .x5
  | .a0 => .x10
  | .a1 => .x11
  | .a2 => .x12
  | .a3 => .x13
  | .a4 => .x14
  | .a5 => .x15
  | .a6 => .x16
  | .a7 => .x17

def ScratchGPR.index : ScratchGPR → regidx
  | .t0 => .Regidx 5
  | .a0 => .Regidx 10
  | .a1 => .Regidx 11
  | .a2 => .Regidx 12
  | .a3 => .Regidx 13
  | .a4 => .Regidx 14
  | .a5 => .Regidx 15
  | .a6 => .Regidx 16
  | .a7 => .Regidx 17

def ScratchGPR.get (s : RAMMachine) : ScratchGPR → Option Address
  | .t0 => s.regs.get? .x5
  | .a0 => s.regs.get? .x10
  | .a1 => s.regs.get? .x11
  | .a2 => s.regs.get? .x12
  | .a3 => s.regs.get? .x13
  | .a4 => s.regs.get? .x14
  | .a5 => s.regs.get? .x15
  | .a6 => s.regs.get? .x16
  | .a7 => s.regs.get? .x17

def ScratchGPR.put (s : RAMMachine) (r : ScratchGPR) (value : Address) : RAMMachine :=
  match r with
  | .t0 => Quic.RISCV64.LinuxRAM.put s .x5 value
  | .a0 => Quic.RISCV64.LinuxRAM.put s .x10 value
  | .a1 => Quic.RISCV64.LinuxRAM.put s .x11 value
  | .a2 => Quic.RISCV64.LinuxRAM.put s .x12 value
  | .a3 => Quic.RISCV64.LinuxRAM.put s .x13 value
  | .a4 => Quic.RISCV64.LinuxRAM.put s .x14 value
  | .a5 => Quic.RISCV64.LinuxRAM.put s .x15 value
  | .a6 => Quic.RISCV64.LinuxRAM.put s .x16 value
  | .a7 => Quic.RISCV64.LinuxRAM.put s .x17 value

theorem ScratchGPR.isScratch (r : ScratchGPR) : ScratchRegister r.reg := by
  cases r <;> simp [ScratchGPR.reg, ScratchRegister]

theorem ScratchGPR.read (s : RAMMachine) (r : ScratchGPR) (v : Address)
    (known : ScratchGPR.get s r = some v) :
    (rX_bits r.index).run s = .ok v s := by
  cases r <;> simp only [ScratchGPR.get] at known
  all_goals simp [ScratchGPR.index, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ known]

theorem ScratchGPR.write (s : RAMMachine) (r : ScratchGPR) (v : Address) :
    (wX_bits r.index v).run s = .ok () (ScratchGPR.put s r v) := by
  cases r <;> rfl

theorem ScratchGPR.get_stage (s : RAMMachine) (r : ScratchGPR) (n : Address) :
    ScratchGPR.get (Quic.RISCV64.LinuxRAM.put s .nextPC n) r = ScratchGPR.get s r := by
  cases r <;> simp [ScratchGPR.get, read_put_other]

theorem ScratchGPR.put_next (s : RAMMachine) (r : ScratchGPR) (value : Address) :
    (ScratchGPR.put s r value).regs.get? .nextPC = s.regs.get? .nextPC := by
  cases r <;> simp [ScratchGPR.put, read_put_other]

theorem ScratchGPR.stable_put (c : Invocation) {s : RAMMachine}
    (live : Tracked c s) (r : ScratchGPR) (v : Address) : Tracked c (ScratchGPR.put s r v) :=
  by
    cases r <;> simp only [ScratchGPR.put] <;> apply RISCV64.stable_put c live <;> simp [ScratchRegister]

theorem read_zero (s : RAMMachine) : (rX_bits (.Regidx 0)).run s = .ok 0 s := rfl

theorem execute_addi (s : RAMMachine) (imm : BitVec 12) (src : regidx) (dst : ScratchGPR)
    (v : Address) (known : (rX_bits src).run s = .ok v s) :
    (execute_ITYPE imm src dst.index .ADDI).run s =
      .ok (.Retire_Success ()) (ScratchGPR.put s dst (v + imm.signExtend 64)) := by
  simp only [execute_ITYPE, run_bind, known, run_pure]
  rw [show sign_extend imm = imm.signExtend 64 from rfl, dst.write]
  rfl

theorem execute_add (s : RAMMachine) (src rhs : regidx) (dst : ScratchGPR)
    (a b : Address) (known : (rX_bits src).run s = .ok a s)
    (knownRhs : (rX_bits rhs).run s = .ok b s) :
    (execute_RTYPE rhs src dst.index .ADD).run s = .ok (.Retire_Success ()) (ScratchGPR.put s dst (a+b)) := by
  simp only [execute_RTYPE, run_bind, known, knownRhs, run_pure]
  rw [dst.write]
  rfl

theorem execute_sub (s : RAMMachine) (src rhs : regidx) (dst : ScratchGPR)
    (a b : Address) (known : (rX_bits src).run s = .ok a s)
    (knownRhs : (rX_bits rhs).run s = .ok b s) :
    (execute_RTYPE rhs src dst.index .SUB).run s = .ok (.Retire_Success ()) (ScratchGPR.put s dst (a-b)) := by
  simp only [execute_RTYPE, run_bind, known, knownRhs, run_pure]
  rw [dst.write]
  rfl

theorem ScratchGPR.get_pc (s : RAMMachine) (r : ScratchGPR) (v : Address) :
    ScratchGPR.get (Quic.RISCV64.LinuxRAM.put s .PC v) r = ScratchGPR.get s r := by
  cases r <;> simp [ScratchGPR.get, read_put_other]

theorem ScratchGPR.get_same (s : RAMMachine) (r : ScratchGPR) (v : Address) :
    ScratchGPR.get (ScratchGPR.put s r v) r = some v := by
  cases r <;> exact read_put _ _ _

theorem ScratchGPR.put_bytes (c : Invocation) (s : RAMMachine) (r : ScratchGPR) (v : Address) :
    bytes c (ScratchGPR.put s r v) = bytes c s := by
  cases r <;> rfl

theorem execute_slli (s : RAMMachine) (imm : BitVec 6) (src : regidx) (dst : ScratchGPR)
    (v : Address) (known : (rX_bits src).run s = .ok v s) :
    (execute_SHIFTIOP imm src dst.index .SLLI).run s =
      .ok (.Retire_Success ()) (ScratchGPR.put s dst (v <<< imm.toNat)) := by
  simp only [execute_SHIFTIOP, run_bind, known, run_pure]
  have count : Sail.BitVec.extractLsb imm ((↑Functions.log2_xlen : Int) - 1).toNat 0 = imm :=
    BitVec.extractLsb'_eq_self
  rw [count]
  erw [show Sail.shift_bits_left v imm = v <<< imm.toNat from rfl]
  rw [dst.write]
  rfl

theorem execute_srli (s : RAMMachine) (imm : BitVec 6) (src : regidx) (dst : ScratchGPR)
    (v : Address) (known : (rX_bits src).run s = .ok v s) :
    (execute_SHIFTIOP imm src dst.index .SRLI).run s =
      .ok (.Retire_Success ()) (ScratchGPR.put s dst (v >>> imm.toNat)) := by
  simp only [execute_SHIFTIOP, run_bind, known, run_pure]
  have count : Sail.BitVec.extractLsb imm ((↑Functions.log2_xlen : Int) - 1).toNat 0 = imm :=
    BitVec.extractLsb'_eq_self
  rw [count]
  erw [show Sail.shift_bits_right v imm = v >>> imm.toNat from rfl]
  rw [dst.write]
  rfl

theorem ScratchGPR.get_other (s : RAMMachine) (r other : ScratchGPR) (v : Address)
    (distinct : other ≠ r) :
    ScratchGPR.get (ScratchGPR.put s r v) other = ScratchGPR.get s other := by
  cases r <;> cases other <;> first
  | exact (distinct rfl).elim
  | exact read_put_other _ _ _ _ (by decide)

end Quic.RangesAdd.RISCV64
