import Proofs.QuicCheckEventRISCV64Front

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
theorem jump30 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 30))
    {x y : Address} (left : s.regs.get? .x7 = some x) (right : s.regs.get? .x28 = some y) :
    Route c s [ev c.g.d.a 30] (jumped c s 34 214 (decide (x.toNat < y.toNat))) := by
  let q := phase c s 34
  have f := h.kept.phaseAt 34
  have rd : (rX_bits (.Regidx 7)).run q = .ok x q := by
    have got : q.regs.get? .x7 = some x := (read_put_other _ _ _ _ (by decide)).trans left
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x7 _ got]
  have rd' : (rX_bits (.Regidx 28)).run q = .ok y q := by
    have got : q.regs.get? .x28 = some y := (read_put_other _ _ _ _ (by decide)).trans right
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x28 _ got]
  by_cases ok : x.toNat < y.toNat
  · rw [jumped,decide_eq_true ok,if_pos rfl]
    refine tick (i := 30) (t := phase c q 214) 9 (by decide) rfl (by decide) pc h.kept.st
      34 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    have staged : q.regs.get? .PC = some (atByte c.g.d.a.entry 30) :=
      (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : atByte c.g.d.a.entry 30 + sign_extend (m := 64) (184 : BitVec 13) =
        atByte c.g.d.a.entry 214 := by
      change c.g.d.a.entry+30#64+184#64 = c.g.d.a.entry+214#64;bv_omega
    have permit := permit_jump q (atByte c.g.d.a.entry 214) (alignedCode c (by decide))
      (c.grants.controls q f.st).2.2.2.2.1
    change (execute_BTYPE 184 (.Regidx 28) (.Regidx 7) .BLTU).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,
      run_read q .PC _ staged,Functions.not]
    erw [delta]
    exact permit
  · rw [jumped,decide_eq_false ok,if_neg (by decide : ¬ false = true)]
    refine tick (i := 30) (t := q) 9 (by decide) rfl (by decide) pc h.kept.st
      34 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    change (execute_BTYPE 184 (.Regidx 28) (.Regidx 7) .BLTU).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,RETIRE_SUCCESS,Functions.not]

theorem jump96 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 96))
    {x y : Address} (left : s.regs.get? .x5 = some x) (right : s.regs.get? .x6 = some y) :
    Route c s [ev c.g.d.a 96] (jumped c s 100 214 (decide (y.toNat ≤ x.toNat))) := by
  let q := phase c s 100
  have f := h.kept.phaseAt 100
  have rd : (rX_bits (.Regidx 5)).run q = .ok x q := by
    have got : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans left
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ got]
  have rd' : (rX_bits (.Regidx 6)).run q = .ok y q := by
    have got : q.regs.get? .x6 = some y := (read_put_other _ _ _ _ (by decide)).trans right
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ got]
  by_cases ok : y.toNat ≤ x.toNat
  · rw [jumped,decide_eq_true ok,if_pos rfl]
    refine tick (i := 96) (t := phase c q 214) 30 (by decide) rfl (by decide) pc h.kept.st
      100 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    have staged : q.regs.get? .PC = some (atByte c.g.d.a.entry 96) :=
      (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : atByte c.g.d.a.entry 96 + sign_extend (m := 64) (118 : BitVec 13) =
        atByte c.g.d.a.entry 214 := by
      change c.g.d.a.entry+96#64+118#64 = c.g.d.a.entry+214#64;bv_omega
    have permit := permit_jump q (atByte c.g.d.a.entry 214) (alignedCode c (by decide))
      (c.grants.controls q f.st).2.2.2.2.1
    change (execute_BTYPE 118 (.Regidx 6) (.Regidx 5) .BGEU).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,
      run_read q .PC _ staged,Functions.not]
    erw [delta]
    exact permit
  · rw [jumped,decide_eq_false ok,if_neg (by decide : ¬ false = true)]
    refine tick (i := 96) (t := q) 30 (by decide) rfl (by decide) pc h.kept.st
      100 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    change (execute_BTYPE 118 (.Regidx 6) (.Regidx 5) .BGEU).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,RETIRE_SUCCESS,Functions.not]

theorem jump176 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 176))
    {x y : Address} (left : s.regs.get? .x6 = some x) (right : s.regs.get? .x5 = some y) :
    Route c s [ev c.g.d.a 176] (jumped c s 180 214 (decide (x.toNat < y.toNat))) := by
  let q := phase c s 180
  have f := h.kept.phaseAt 180
  have rd : (rX_bits (.Regidx 6)).run q = .ok x q := by
    have got : q.regs.get? .x6 = some x := (read_put_other _ _ _ _ (by decide)).trans left
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ got]
  have rd' : (rX_bits (.Regidx 5)).run q = .ok y q := by
    have got : q.regs.get? .x5 = some y := (read_put_other _ _ _ _ (by decide)).trans right
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ got]
  by_cases ok : x.toNat < y.toNat
  · rw [jumped,decide_eq_true ok,if_pos rfl]
    refine tick (i := 176) (t := phase c q 214) 53 (by decide) rfl (by decide) pc h.kept.st
      180 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    have staged : q.regs.get? .PC = some (atByte c.g.d.a.entry 176) :=
      (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : atByte c.g.d.a.entry 176 + sign_extend (m := 64) (38 : BitVec 13) =
        atByte c.g.d.a.entry 214 := by
      change c.g.d.a.entry+176#64+38#64 = c.g.d.a.entry+214#64;bv_omega
    have permit := permit_jump q (atByte c.g.d.a.entry 214) (alignedCode c (by decide))
      (c.grants.controls q f.st).2.2.2.2.1
    change (execute_BTYPE 38 (.Regidx 5) (.Regidx 6) .BLTU).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,
      run_read q .PC _ staged,Functions.not]
    erw [delta]
    exact permit
  · rw [jumped,decide_eq_false ok,if_neg (by decide : ¬ false = true)]
    refine tick (i := 176) (t := q) 53 (by decide) rfl (by decide) pc h.kept.st
      180 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    change (execute_BTYPE 38 (.Regidx 5) (.Regidx 6) .BLTU).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,RETIRE_SUCCESS,Functions.not]

theorem jump104 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 104))
    {x y : Address} (left : s.regs.get? .x28 = some x) (right : s.regs.get? .x5 = some y) :
    Route c s [ev c.g.d.a 104] (jumped c s 108 214 (decide (x.toNat < y.toNat))) := by
  let q := phase c s 108
  have f := h.kept.phaseAt 108
  have rd : (rX_bits (.Regidx 28)).run q = .ok x q := by
    have got : q.regs.get? .x28 = some x := (read_put_other _ _ _ _ (by decide)).trans left
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x28 _ got]
  have rd' : (rX_bits (.Regidx 5)).run q = .ok y q := by
    have got : q.regs.get? .x5 = some y := (read_put_other _ _ _ _ (by decide)).trans right
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ got]
  by_cases ok : x.toNat < y.toNat
  · rw [jumped,decide_eq_true ok,if_pos rfl]
    refine tick (i := 104) (t := phase c q 214) 32 (by decide) rfl (by decide) pc h.kept.st
      108 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    have staged : q.regs.get? .PC = some (atByte c.g.d.a.entry 104) :=
      (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : atByte c.g.d.a.entry 104 + sign_extend (m := 64) (110 : BitVec 13) =
        atByte c.g.d.a.entry 214 := by
      change c.g.d.a.entry+104#64+110#64 = c.g.d.a.entry+214#64;bv_omega
    have permit := permit_jump q (atByte c.g.d.a.entry 214) (alignedCode c (by decide))
      (c.grants.controls q f.st).2.2.2.2.1
    change (execute_BTYPE 110 (.Regidx 5) (.Regidx 28) .BLTU).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,
      run_read q .PC _ staged,Functions.not]
    erw [delta]
    exact permit
  · rw [jumped,decide_eq_false ok,if_neg (by decide : ¬ false = true)]
    refine tick (i := 104) (t := q) 32 (by decide) rfl (by decide) pc h.kept.st
      108 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    change (execute_BTYPE 110 (.Regidx 5) (.Regidx 28) .BLTU).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,RETIRE_SUCCESS,Functions.not]

end Quic.CheckEvent.RVBody
