import Proofs.QuicCheckEventRISCV64Loads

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
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.CloseTimer.RISCV64 (add_immediate)
theorem jump10 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 10))
    {x y : Address} (left : s.regs.get? .x7 = some x) (right : s.regs.get? .x5 = some y) :
    Route c s [ev c.g.d.a 10] (jumped c s 14 214 (decide (x.toNat < y.toNat))) := by
  let q := phase c s 14
  have f := h.kept.phaseAt 14
  have rd : (rX_bits (.Regidx 7)).run q = .ok x q := by
    have got : q.regs.get? .x7 = some x := (read_put_other _ _ _ _ (by decide)).trans left
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x7 _ got]
  have rd' : (rX_bits (.Regidx 5)).run q = .ok y q := by
    have got : q.regs.get? .x5 = some y := (read_put_other _ _ _ _ (by decide)).trans right
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ got]
  by_cases ok : x.toNat < y.toNat
  · rw [jumped,decide_eq_true ok,if_pos rfl]
    refine tick (i := 10) (t := phase c q 214) 4 (by decide) rfl (by decide) pc h.kept.st
      14 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    have staged : q.regs.get? .PC = some (atByte c.g.d.a.entry 10) :=
      (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : atByte c.g.d.a.entry 10 + sign_extend (m := 64) (204 : BitVec 13) =
        atByte c.g.d.a.entry 214 := by
      change c.g.d.a.entry+10#64+204#64 = c.g.d.a.entry+214#64;bv_omega
    have permit := permit_jump q (atByte c.g.d.a.entry 214) (alignedCode c (by decide))
      (c.grants.controls q f.st).2.2.2.2.1
    change (execute_BTYPE 204 (.Regidx 5) (.Regidx 7) .BLTU).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,
      run_read q .PC _ staged,Functions.not]
    erw [delta]
    exact permit
  · rw [jumped,decide_eq_false ok,if_neg (by decide : ¬ false = true)]
    refine tick (i := 10) (t := q) 4 (by decide) rfl (by decide) pc h.kept.st
      14 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    change (execute_BTYPE 204 (.Regidx 5) (.Regidx 7) .BLTU).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,RETIRE_SUCCESS,Functions.not]

theorem cmp8 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 8)) {x : Address} (lhs : s.regs.get? .x7 = some (x)) :
    Route c s [ev c.g.d.a 8,ev c.g.d.a 10]
      (jumped c (write c s 10 .x5 16) 14 214 (decide (x.toNat < 16))) := by
  let q := write c s 10 .x5 16
  have first : Route c s [ev c.g.d.a 8] q ∧ Kept c q := by
    refine quiet (i := 8) (j := 3) (fall := 10) (r := .x5) (op := .C_LI (16, .Regidx 5))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch]) pc h.kept ?_
    exact add_immediate 16 (.Regidx 0) (.Regidx 5) 0 (by rfl) (by rfl)
  have live := h.writeReg 10 .x5 16 (by simp [scratch]) (by decide)
  have l : q.regs.get? .x7 = some x := by
    simp (disch := decide) only [q,write,phase,setReg,read_put_other,lhs]
  have rhs : q.regs.get? .x5 = some 16 := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  exact first.1.append (jump10 live (read_put _ _ _) l rhs)

theorem jump18 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 18))
    {x y : Address} (left : s.regs.get? .x28 = some x) (right : s.regs.get? .x5 = some y) :
    Route c s [ev c.g.d.a 18] (jumped c s 22 214 (decide (x.toNat < y.toNat))) := by
  let q := phase c s 22
  have f := h.kept.phaseAt 22
  have rd : (rX_bits (.Regidx 28)).run q = .ok x q := by
    have got : q.regs.get? .x28 = some x := (read_put_other _ _ _ _ (by decide)).trans left
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x28 _ got]
  have rd' : (rX_bits (.Regidx 5)).run q = .ok y q := by
    have got : q.regs.get? .x5 = some y := (read_put_other _ _ _ _ (by decide)).trans right
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ got]
  by_cases ok : x.toNat < y.toNat
  · rw [jumped,decide_eq_true ok,if_pos rfl]
    refine tick (i := 18) (t := phase c q 214) 6 (by decide) rfl (by decide) pc h.kept.st
      22 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    have staged : q.regs.get? .PC = some (atByte c.g.d.a.entry 18) :=
      (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : atByte c.g.d.a.entry 18 + sign_extend (m := 64) (196 : BitVec 13) =
        atByte c.g.d.a.entry 214 := by
      change c.g.d.a.entry+18#64+196#64 = c.g.d.a.entry+214#64;bv_omega
    have permit := permit_jump q (atByte c.g.d.a.entry 214) (alignedCode c (by decide))
      (c.grants.controls q f.st).2.2.2.2.1
    change (execute_BTYPE 196 (.Regidx 5) (.Regidx 28) .BLTU).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,
      run_read q .PC _ staged,Functions.not]
    erw [delta]
    exact permit
  · rw [jumped,decide_eq_false ok,if_neg (by decide : ¬ false = true)]
    refine tick (i := 18) (t := q) 6 (by decide) rfl (by decide) pc h.kept.st
      22 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    change (execute_BTYPE 196 (.Regidx 5) (.Regidx 28) .BLTU).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,RETIRE_SUCCESS,Functions.not]

end Quic.CheckEvent.RVBody
