import Proofs.QuicCheckEventRISCV64Bounds

noncomputable section
namespace Quic.CheckEvent.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs Agrees)
open Quic.SetLossTimer.RFC9002 (Prefix First)
open Quic.StreamLoss.RVBody (executeBody Site)
set_option maxRecDepth 23000
set_option maxHeartbeats 2200000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}


set_option linter.unusedSimpArgs false
theorem op22 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 22))
    {x : Address} (hx : s.regs.get? .x28 = some (x)) :
    Route c s [ev c.g.d.a 22] (write c s 26 .x6 (x &&& 7)) := by
  let q := phase c s 26
  have rx : (rX_bits (.Regidx 28)).run q = .ok x q := by
    have got : q.regs.get? .x28 = some x := (read_put_other _ _ _ _ (by decide)).trans hx
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x28 _ got]
  suffices Route c s [ev c.g.d.a 22] (write c s 26 .x6 (x &&& 7)) ∧ Kept c (write c s 26 .x6 (x &&& 7)) from this.1
  refine quiet (i := 22) (j := 7) (fall := 26) (r := .x6) (op := .ITYPE (7, .Regidx 28, .Regidx 6, .ANDI))
    (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl) (by simp [scratch]) pc h.kept ?_
  change (execute_ITYPE 7 (.Regidx 28) (.Regidx 6) .ANDI).run q = _
  simp only [execute_ITYPE,run_bind,run_pure,rx]
  all_goals rfl

theorem op94 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 94)) :
    Route c s [ev c.g.d.a 94] (write c s 96 .x6 65536) := by
  let q := phase c s 96
  suffices Route c s [ev c.g.d.a 94] (write c s 96 .x6 65536) ∧ Kept c (write c s 96 .x6 65536) from this.1
  refine quiet (i := 94) (j := 29) (fall := 96) (r := .x6) (op := .C_LUI (16, .Regidx 6))
    (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl) (by simp [scratch]) pc h.kept ?_
  all_goals rfl

theorem op100 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 100))
    {x : Address} (hx : s.regs.get? .x5 = some (x)) :
    Route c s [ev c.g.d.a 100] (write c s 104 .x5 (x+64)) := by
  let q := phase c s 104
  have rx : (rX_bits (.Regidx 5)).run q = .ok x q := by
    have got : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans hx
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ got]
  suffices Route c s [ev c.g.d.a 100] (write c s 104 .x5 (x+64)) ∧ Kept c (write c s 104 .x5 (x+64)) from this.1
  refine quiet (i := 100) (j := 31) (fall := 104) (r := .x5) (op := .ITYPE (64, .Regidx 5, .Regidx 5, .ADDI))
    (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl) (by simp [scratch]) pc h.kept ?_
  change (execute_ITYPE 64 (.Regidx 5) (.Regidx 5) .ADDI).run q = _
  simp only [execute_ITYPE,run_bind,run_pure,rx]
  all_goals rfl

theorem op172 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 172))
    {x : Address} (hx : s.regs.get? .x28 = some (x)) (hy : s.regs.get? .x6 = some (32)) :
    Route c s [ev c.g.d.a 172] (write c s 176 .x6 (x-32)) := by
  let q := phase c s 176
  have rx : (rX_bits (.Regidx 28)).run q = .ok x q := by
    have got : q.regs.get? .x28 = some x := (read_put_other _ _ _ _ (by decide)).trans hx
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x28 _ got]
  have ry : (rX_bits (.Regidx 6)).run q = .ok 32 q := by
    have got : q.regs.get? .x6 = some 32 := (read_put_other _ _ _ _ (by decide)).trans hy
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ got]
  suffices Route c s [ev c.g.d.a 172] (write c s 176 .x6 (x-32)) ∧ Kept c (write c s 176 .x6 (x-32)) from this.1
  refine quiet (i := 172) (j := 52) (fall := 176) (r := .x6) (op := .RTYPE (.Regidx 6, .Regidx 28, .Regidx 6, .SUB))
    (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl) (by simp [scratch]) pc h.kept ?_
  change (execute_RTYPE (.Regidx 6) (.Regidx 28) (.Regidx 6) .SUB).run q = _
  simp only [execute_RTYPE,run_bind,run_pure,rx,ry]
  all_goals rfl

theorem op202 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 202))
    {x : Address} (hx : s.regs.get? .x5 = some (x)) :
    Route c s [ev c.g.d.a 202] (write c s 206 .x5 (x >>> 62)) := by
  let q := phase c s 206
  have rx : (rX_bits (.Regidx 5)).run q = .ok x q := by
    have got : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans hx
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ got]
  suffices Route c s [ev c.g.d.a 202] (write c s 206 .x5 (x >>> 62)) ∧ Kept c (write c s 206 .x5 (x >>> 62)) from this.1
  refine quiet (i := 202) (j := 61) (fall := 206) (r := .x5) (op := .SHIFTIOP (62, .Regidx 5, .Regidx 5, .SRLI))
    (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl) (by simp [scratch]) pc h.kept ?_
  change (execute_SHIFTIOP 62 (.Regidx 5) (.Regidx 5) .SRLI).run q = _
  simp only [execute_SHIFTIOP,run_bind,run_pure,rx]
  all_goals rfl

end Quic.CheckEvent.RVBody
