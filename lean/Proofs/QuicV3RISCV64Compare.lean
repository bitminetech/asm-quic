import Proofs.QuicV3RISCV64Start

noncomputable section
namespace Quic.V3.RVBody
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
variable {vs : List Address} {i k j : Nat}

open Sail.ConcurrencyInterfaceV1.PreSail

def jumped (c : Call) (s : RAMMachine) (fall dest : Nat) (taken : Bool) :=
  let q := phase c s fall
  if taken then setReg (phase c q dest) .PC (atByte c.g.d.a.entry dest)
  else setReg q .PC (atByte c.g.d.a.entry fall)

theorem cursorTest (h : Live c s vs) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 8))
    {x y : Address} (left : s.regs.get? .x5 = some (x)) (right : s.regs.get? .x11 = some (y)) :
    Route c s [ev c.g.d.a 8]
      (jumped c s 12 86 (decide (y.toNat ≤ x.toNat))) := by
  let q := phase c s 12
  have f := h.kept.phaseAt 12
  have rd : (rX_bits (.Regidx 5)).run q = .ok x q := by
    have got : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans left
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ got]
  have rd' : (rX_bits (.Regidx 11)).run q = .ok y q := by
    have got : q.regs.get? .x11 = some y := (read_put_other _ _ _ _ (by decide)).trans right
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x11 _ got]
  by_cases ok : y.toNat ≤ x.toNat
  · rw [jumped,decide_eq_true ok,if_pos rfl]
    refine tick (i := 8) (t := phase c q 86) 3 (by decide) rfl (by decide) pc h.kept.st
      12 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    have staged : q.regs.get? .PC = some (atByte c.g.d.a.entry 8) :=
      (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : atByte c.g.d.a.entry 8 + sign_extend (m := 64) (78 : BitVec 13) =
        atByte c.g.d.a.entry 86 := by
      change c.g.d.a.entry+8#64+78#64 = c.g.d.a.entry+86#64;bv_omega
    have permit := permit_jump q (atByte c.g.d.a.entry 86) (alignedCode c (by decide))
      (c.grants.controls q f.st).2.2.2.2.1
    change (execute_BTYPE 78 (.Regidx 11) (.Regidx 5) .BGEU).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,
      run_read q .PC _ staged,Functions.not]
    erw [delta]
    exact permit
  · rw [jumped,decide_eq_false ok,if_neg (by decide : ¬ false = true)]
    refine tick (i := 8) (t := q) 3 (by decide) rfl (by decide) pc h.kept.st
      12 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    change (execute_BTYPE 78 (.Regidx 11) (.Regidx 5) .BGEU).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,
      RETIRE_SUCCESS,Functions.not]

theorem roomTest (h : Live c s vs) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 34))
    {x y : Address} (left : s.regs.get? .x15 = some (x)) (right : s.regs.get? .x14 = some (y)) :
    Route c s [ev c.g.d.a 34]
      (jumped c s 38 86 (decide (x.toNat < y.toNat))) := by
  let q := phase c s 38
  have f := h.kept.phaseAt 38
  have rd : (rX_bits (.Regidx 15)).run q = .ok x q := by
    have got : q.regs.get? .x15 = some x := (read_put_other _ _ _ _ (by decide)).trans left
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x15 _ got]
  have rd' : (rX_bits (.Regidx 14)).run q = .ok y q := by
    have got : q.regs.get? .x14 = some y := (read_put_other _ _ _ _ (by decide)).trans right
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x14 _ got]
  by_cases ok : x.toNat < y.toNat
  · rw [jumped,decide_eq_true ok,if_pos rfl]
    refine tick (i := 34) (t := phase c q 86) 10 (by decide) rfl (by decide) pc h.kept.st
      38 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    have staged : q.regs.get? .PC = some (atByte c.g.d.a.entry 34) :=
      (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : atByte c.g.d.a.entry 34 + sign_extend (m := 64) (52 : BitVec 13) =
        atByte c.g.d.a.entry 86 := by
      change c.g.d.a.entry+34#64+52#64 = c.g.d.a.entry+86#64;bv_omega
    have permit := permit_jump q (atByte c.g.d.a.entry 86) (alignedCode c (by decide))
      (c.grants.controls q f.st).2.2.2.2.1
    change (execute_BTYPE 52 (.Regidx 14) (.Regidx 15) .BLTU).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,
      run_read q .PC _ staged,Functions.not]
    erw [delta]
    exact permit
  · rw [jumped,decide_eq_false ok,if_neg (by decide : ¬ false = true)]
    refine tick (i := 34) (t := q) 10 (by decide) rfl (by decide) pc h.kept.st
      38 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    change (execute_BTYPE 52 (.Regidx 14) (.Regidx 15) .BLTU).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,
      RETIRE_SUCCESS,Functions.not]

theorem innerTest (h : Live c s vs) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 46))
    {x y : Address} (left : s.regs.get? .x5 = some (x)) (right : s.regs.get? .x14 = some (y)) :
    Route c s [ev c.g.d.a 46]
      (jumped c s 50 68 (decide (y.toNat ≤ x.toNat))) := by
  let q := phase c s 50
  have f := h.kept.phaseAt 50
  have rd : (rX_bits (.Regidx 5)).run q = .ok x q := by
    have got : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans left
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ got]
  have rd' : (rX_bits (.Regidx 14)).run q = .ok y q := by
    have got : q.regs.get? .x14 = some y := (read_put_other _ _ _ _ (by decide)).trans right
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x14 _ got]
  by_cases ok : y.toNat ≤ x.toNat
  · rw [jumped,decide_eq_true ok,if_pos rfl]
    refine tick (i := 46) (t := phase c q 68) 14 (by decide) rfl (by decide) pc h.kept.st
      50 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    have staged : q.regs.get? .PC = some (atByte c.g.d.a.entry 46) :=
      (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : atByte c.g.d.a.entry 46 + sign_extend (m := 64) (22 : BitVec 13) =
        atByte c.g.d.a.entry 68 := by
      change c.g.d.a.entry+46#64+22#64 = c.g.d.a.entry+68#64;bv_omega
    have permit := permit_jump q (atByte c.g.d.a.entry 68) (alignedCode c (by decide))
      (c.grants.controls q f.st).2.2.2.2.1
    change (execute_BTYPE 22 (.Regidx 14) (.Regidx 5) .BGEU).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,
      run_read q .PC _ staged,Functions.not]
    erw [delta]
    exact permit
  · rw [jumped,decide_eq_false ok,if_neg (by decide : ¬ false = true)]
    refine tick (i := 46) (t := q) 14 (by decide) rfl (by decide) pc h.kept.st
      50 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    change (execute_BTYPE 22 (.Regidx 14) (.Regidx 5) .BGEU).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,
      RETIRE_SUCCESS,Functions.not]

end Quic.V3.RVBody
