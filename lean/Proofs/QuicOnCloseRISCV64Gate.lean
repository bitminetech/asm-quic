import Proofs.QuicOnCloseRISCV64State

noncomputable section
namespace Quic.OnClose.RVBody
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

open Quic.Lookup.RVBody (viewEq)
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

variable (c : Call)
def boundReg (s : RAMMachine) := write c s 38 .x6 3
def gateSite := if 3 ≤ c.g.d.selected.state.toNat then 74 else 42
def gated (s : RAMMachine) :=
  let q := phase c (boundReg c s) 42
  if 3 ≤ c.g.d.selected.state.toNat then setReg (phase c q 74) .PC (atByte c.g.d.entry 74)
  else setReg q .PC (atByte c.g.d.entry 42)

theorem gateRun (k : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.entry 36))
    (got : s.regs.get? .x5 = some c.g.d.selected.state) :
    Route c s [ev c.g.d 36,ev c.g.d 38] (gated c s) ∧ Kept c (gated c s) := by
  have bound : Route c s [ev c.g.d 36] (boundReg c s) ∧ Kept c (boundReg c s) := by
    refine quiet (i := 36) (j := 14) (fall := 38) (r := .x6) (op := .C_LI (3,.Regidx 6))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch]) pc k ?_
    exact add_immediate 3 (.Regidx 0) (.Regidx 6) 0 rfl rfl
  let a := boundReg c s
  let q := phase c a 42
  have f := bound.2.phaseAt 42
  have loc : a.regs.get? .PC = some (atByte c.g.d.entry 38) := read_put _ _ _
  have rd : (rX_bits (.Regidx 5)).run q = .ok c.g.d.selected.state q := by
    have ok : q.regs.get? .x5 = some c.g.d.selected.state := by
      simp (disch := decide) only [q,a,boundReg,write,phase,setReg,read_put_other,got]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ ok]
  have rd' : (rX_bits (.Regidx 6)).run q = .ok 3 q := by
    have ok : q.regs.get? .x6 = some 3 := by
      simp (disch := decide) only [q,a,boundReg,write,phase,setReg,read_put_other,read_put]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ ok]
  have ge : zopz0zKzJ_u c.g.d.selected.state 3 = true ↔ 3 ≤ c.g.d.selected.state.toNat := by
    simp [zopz0zKzJ_u,Sail.BitVec.toNatInt] <;> omega
  unfold gated
  by_cases ok : 3 ≤ c.g.d.selected.state.toNat
  · simp only [if_pos ok]
    refine ⟨.cons bound.1 (tick (i := 38) (t := phase c q 74) 15 (by decide) rfl
      (by decide) loc bound.2.st 42 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad)
      (fun _ _ bad => by cases bad) ?_ (read_put _ _ _)),(f.phaseAt 74).set .PC _ (by simp [scratch])⟩
    have staged : q.regs.get? .PC = some (atByte c.g.d.entry 38) :=
      (read_put_other _ _ _ _ (by decide)).trans loc
    have delta : atByte c.g.d.entry 38 + sign_extend (m := 64) (36 : BitVec 13) =
        atByte c.g.d.entry 74 := by
      change c.g.d.entry+38#64+36#64 = c.g.d.entry+74#64;bv_omega
    have permit := permit_jump q (atByte c.g.d.entry 74) (alignedCode c (by decide))
      (c.grants.controls q f.st).2.2.2.2.1
    change (execute_BTYPE 36 (.Regidx 6) (.Regidx 5) .BGEU).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd',ge.mpr ok,if_true,
      run_read q .PC _ staged,delta,permit]
    all_goals rfl
  · simp only [if_neg ok]
    refine ⟨.cons bound.1 (tick (i := 38) (t := q) 15 (by decide) rfl
      (by decide) loc bound.2.st 42 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad)
      (fun _ _ bad => by cases bad) ?_ (read_put _ _ _)),f.set .PC _ (by simp [scratch])⟩
    change (execute_BTYPE 36 (.Regidx 6) (.Regidx 5) .BGEU).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd',Bool.eq_false_iff.mpr (mt ge.mp ok),Bool.false_eq_true,if_false]
    all_goals rfl

end Quic.OnClose.RVBody
