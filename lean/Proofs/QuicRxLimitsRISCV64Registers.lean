import Proofs.QuicRxLimitsRISCV64Steps
import Proofs.QuicRxLimitsArithmetic
import Proofs.QuicRxLimitsGeometry

set_option maxHeartbeats 10000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.RxLimits.RISCV64

open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

inductive Gpr where
  | x5 | x6 | x7 | x10 | x11 | x12 | x13 | x14 | x15 | x16 | x17
  deriving DecidableEq

def Gpr.arch : Gpr → Register
  | .x5 => .x5
  | .x6 => .x6
  | .x7 => .x7
  | .x10 => .x10
  | .x11 => .x11
  | .x12 => .x12
  | .x13 => .x13
  | .x14 => .x14
  | .x15 => .x15
  | .x16 => .x16
  | .x17 => .x17

def Gpr.idx : Gpr → BitVec 5
  | .x5 => 5
  | .x6 => 6
  | .x7 => 7
  | .x10 => 10
  | .x11 => 11
  | .x12 => 12
  | .x13 => 13
  | .x14 => 14
  | .x15 => 15
  | .x16 => 16
  | .x17 => 17


theorem Gpr.wordType (q : Gpr) : RegisterType q.arch = Word := by
  cases q <;> rfl

def Gpr.get : Gpr → RAMMachine → Option Word
  | .x5, s => s.regs.get? .x5
  | .x6, s => s.regs.get? .x6
  | .x7, s => s.regs.get? .x7
  | .x10, s => s.regs.get? .x10
  | .x11, s => s.regs.get? .x11
  | .x12, s => s.regs.get? .x12
  | .x13, s => s.regs.get? .x13
  | .x14, s => s.regs.get? .x14
  | .x15, s => s.regs.get? .x15
  | .x16, s => s.regs.get? .x16
  | .x17, s => s.regs.get? .x17

def Gpr.set : Gpr → RAMMachine → Word → RAMMachine
  | .x5, s, v => put s .x5 v
  | .x6, s, v => put s .x6 v
  | .x7, s, v => put s .x7 v
  | .x10, s, v => put s .x10 v
  | .x11, s, v => put s .x11 v
  | .x12, s, v => put s .x12 v
  | .x13, s, v => put s .x13 v
  | .x14, s, v => put s .x14 v
  | .x15, s, v => put s .x15 v
  | .x16, s, v => put s .x16 v
  | .x17, s, v => put s .x17 v

theorem Gpr.read (q : Gpr) (s : RAMMachine) (v : Word) (h : q.get s = some v) :
    (rX_bits (r q.idx)).run s = .ok v s := by
  cases q <;> simp only [Gpr.get] at h <;>
    simp [Gpr.idx, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ h]

theorem Gpr.write (q : Gpr) (s : RAMMachine) (v : Word) :
    (wX_bits (r q.idx) v).run s = .ok () (q.set s v) := by
  cases q <;> rfl

theorem Gpr.get_set (q : Gpr) (s : RAMMachine) (v : Word) : q.get (q.set s v) = some v := by
  cases q <;> exact read_put _ _ _

theorem Gpr.get_set_other (a b : Gpr) (s : RAMMachine) (v : Word) (different : a ≠ b) :
    a.get (b.set s v) = a.get s := by
  cases a <;> cases b <;> first
    | contradiction
    | simp [Gpr.get, Gpr.set, put, Std.ExtDHashMap.get?_insert]

theorem Gpr.get_pc (q : Gpr) (s : RAMMachine) (v : Address) :
    q.get (put s .PC v) = q.get s := by
  cases q <;> exact read_put_other _ _ _ _ (by decide)

theorem Gpr.get_next (q : Gpr) (s : RAMMachine) (v : Address) :
    q.get (put s .nextPC v) = q.get s := by
  cases q <;> exact read_put_other _ _ _ _ (by decide)

theorem Gpr.reg_ne_next (q : Gpr) : q.arch ≠ .nextPC := by cases q <;> decide

theorem Gpr.reg_ne_pc (q : Gpr) : q.arch ≠ .PC := by cases q <;> decide

theorem Gpr.scratch (q : Gpr) : ScratchRegister q.arch := by
  cases q <;> simp [Gpr.arch, ScratchRegister]

/-- Only register x0 is read without a backing architectural register. -/
def getSource (s : RAMMachine) : Option Gpr → Option Word
  | none => some 0
  | some q => q.get s

def sourceIndex : Option Gpr → BitVec 5
  | none => 0
  | some q => q.idx

theorem readSource (s : RAMMachine) (q : Option Gpr) (v : Word) (h : getSource s q = some v) :
    (rX_bits (r (sourceIndex q))).run s = .ok v s := by
  cases q with
  | none =>
    change some 0 = some v at h
    cases h
    rfl
  | some q => exact q.read s v h

theorem getSource_next (s : RAMMachine) (q : Option Gpr) (pc : Address) :
    getSource (put s .nextPC pc) q = getSource s q := by
  cases q
  · rfl
  · exact Gpr.get_next ..

def update (s : RAMMachine) (q : Gpr) (v : Word) (pc : Address) : RAMMachine :=
  put (q.set (put s .nextPC pc) v) .PC pc

@[simp] theorem memUpdate (t : RAMMachine) (q : Gpr) (v : Word) (pc : Address) :
    (update t q v pc).mem = t.mem := by
  cases q <;> rfl

end Quic.RxLimits.RISCV64
