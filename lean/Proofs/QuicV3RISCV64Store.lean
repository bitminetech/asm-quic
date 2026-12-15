import Proofs.QuicV3RISCV64Put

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

open Quic.CloseTimer.RISCV64 (wordRegs)
open Sail.ConcurrencyInterfaceV1.PreSail

theorem at70 (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 70))
    {x : Address} (hx : s.regs.get? .x12 = some x) :
    Route c s [ev c.g.d.a 70] (write c s 72 .x12 (x+8)) ∧
      Kept c (write c s 72 .x12 (x+8)) := by
  let q := phase c s 72
  have rx : (rX_bits (.Regidx 12)).run q = .ok x q := by
    have got : q.regs.get? .x12 = some x := (read_put_other _ _ _ _ (by decide)).trans hx
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x12 _ got]
  refine quiet (i := 70) (j := 22) (fall := 72) (r := .x12) (op := .C_ADDI (8,.Regidx 12))
    (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl) (by simp [scratch]) pc h ?_
  change (execute_ITYPE 8 (.Regidx 12) (.Regidx 12) .ADDI).run q = _
  simp only [execute_ITYPE,run_bind,run_pure,rx]
  all_goals rfl

theorem at72 (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 72))
    {x : Address} (hx : s.regs.get? .x6 = some x) :
    Route c s [ev c.g.d.a 72] (write c s 74 .x6 (x+(-1#64))) ∧
      Kept c (write c s 74 .x6 (x+(-1#64))) := by
  let q := phase c s 74
  have rx : (rX_bits (.Regidx 6)).run q = .ok x q := by
    have got : q.regs.get? .x6 = some x := (read_put_other _ _ _ _ (by decide)).trans hx
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ got]
  refine quiet (i := 72) (j := 23) (fall := 74) (r := .x6) (op := .C_ADDI (-1,.Regidx 6))
    (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl) (by simp [scratch]) pc h ?_
  change (execute_ITYPE (-1) (.Regidx 6) (.Regidx 6) .ADDI).run q = _
  simp only [execute_ITYPE,run_bind,run_pure,rx]
  all_goals rfl

theorem jumpCounter (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 74))
    (left : s.regs.get? .x6 = some (num k)) (small : k ≤ 2) (ok : k ≠ 0) :
    (execute_BTYPE (-66) (.Regidx 0) (.Regidx 6) .BNE).run (phase c s 78) =
      .ok (.Retire_Success ()) (phase c (phase c s 78) 8) := by
  let q := phase c s 78
  have f := h.phaseAt 78
  have rd : (rX_bits (.Regidx 6)).run q = .ok (num k) q := by
    have got : q.regs.get? .x6 = some (num k) := (read_put_other _ _ _ _ (by decide)).trans left
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ got]
  have zero : (rX_bits (.Regidx 0)).run q = .ok 0 q := rfl
  have staged : q.regs.get? .PC = some (atByte c.g.d.a.entry 74) :=
    (read_put_other _ _ _ _ (by decide)).trans pc
  have delta : atByte c.g.d.a.entry 74 + sign_extend (m := 64) (-66 : BitVec 13) =
      atByte c.g.d.a.entry 8 := by
    change c.g.d.a.entry+74#64+(-66#64) = c.g.d.a.entry+8#64
    rw [BitVec.add_assoc];rfl
  have permit := permit_jump q (atByte c.g.d.a.entry 8) (alignedCode c (by decide))
    (c.grants.controls q f.st).2.2.2.2.1
  have ne : num k ≠ 0 := by
    rcases (show k=1 ∨ k=2 by omega) with rfl|rfl <;> decide
  change (execute_BTYPE (-66) (.Regidx 0) (.Regidx 6) .BNE).run q = _
  simp only [execute_BTYPE,run_bind,run_pure,rd,zero]
  simp only [bne_iff_ne,beq_iff_eq,if_pos ne,if_neg ne,run_read q .PC _ staged,Functions.not,run_bind,run_pure,delta,permit]
  all_goals try rfl

theorem stayCounter (c : Call)
    (left : s.regs.get? .x6 = some (num k)) (ok : ¬ k ≠ 0) :
    (execute_BTYPE (-66) (.Regidx 0) (.Regidx 6) .BNE).run (phase c s 78) =
      .ok (.Retire_Success ()) (phase c s 78) := by
  let q := phase c s 78
  have rd : (rX_bits (.Regidx 6)).run q = .ok (num k) q := by
    have got : q.regs.get? .x6 = some (num k) := (read_put_other _ _ _ _ (by decide)).trans left
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ got]
  have zero : (rX_bits (.Regidx 0)).run q = .ok 0 q := rfl
  change (execute_BTYPE (-66) (.Regidx 0) (.Regidx 6) .BNE).run q = _
  simp only [execute_BTYPE,run_bind,run_pure,rd,zero]
  simp [show k = 0 by omega,num,RETIRE_SUCCESS,Functions.not]
  rfl

theorem repeatTest (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 74))
    (left : s.regs.get? .x6 = some (num k)) (small : k ≤ 2) :
    Route c s [ev c.g.d.a 74] (jumped c s 78 8 (decide (k ≠ 0))) := by
  let q := phase c s 78
  by_cases ok : k ≠ 0
  · rw [jumped,decide_eq_true ok,if_pos rfl]
    refine tick (i := 74) (t := phase c q 8) 24 (by decide) rfl (by decide) pc h.st
      78 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    exact jumpCounter h pc left small ok
  · rw [jumped,decide_eq_false ok,if_neg (by decide : ¬ false = true)]
    refine tick (i := 74) (t := q) 24 (by decide) rfl (by decide) pc h.st
      78 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    exact stayCounter c left ok

theorem store (h : Copying c s vs k i (width c i - 1)) :
    ∃ t, Route c s ((blocks c.g.d.a).store (2-k)) t ∧
      Ready c t (vs ++ [field model c i]) k (i+width c i) := by
  obtain ⟨q,path,g,pcopy,pc⟩ := complete h
  have len := g.len
  have small : k ≤ 2 := by omega
  have count : vs.length = 2-k := by omega
  let v := field model c i
  let u := stored c q vs.length 70 v
  obtain ⟨one,gu,pu⟩ := putField g.toLive (by omega) pc g.output pcopy
  change u.regs.get? .PC = some (atByte c.g.d.a.entry 70) at pu
  have len' : (vs ++ [v]).length + k = 3 := by simp;omega
  have casesK : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  let y := write c u 72 .x12 (c.g.d.a.slot (vs.length+1))
  let z := write c y 74 .x6 (num k)
  have two : Route c u [ev c.g.d.a 70] y ∧ Kept c y := by
    have out : u.regs.get? .x12 = some (c.g.d.a.slot vs.length) := by
      simp (disch := decide) only [u,stored,phase,setReg,read_put_other,wordRegs,g.output]
    have e := at70 gu.kept pu out
    rw [slotNext] at e
    exact e
  have three : Route c y [ev c.g.d.a 72] z ∧ Kept c z := by
    have left : y.regs.get? .x6 = some (num (k+1)) := by
      simp (disch := decide) only [y,write,u,stored,phase,setReg,read_put_other,wordRegs,g.left]
    have sub : num (k+1)+(-1#64) = num k := by rcases casesK with rfl|rfl|rfl <;> decide
    have e := at72 two.2 (read_put _ _ _) left
    rw [sub] at e
    exact e
  have left : z.regs.get? .x6 = some (num k) := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have four := repeatTest three.2 (read_put _ _ _) left small
  have live : Live c z (vs ++ [v]) := ⟨three.2,gu.written⟩
  rw [← count]
  by_cases ok : k = 0
  · rw [jumped,if_neg (by simp [ok])] at four
    refine ⟨_,(((path.append one).append two.1).append three.1).append four,
      ⟨⟨live.phasePC 78,len',g.low,g.high,?_,?_,?_,?_,?_⟩,by rw [if_pos ok];exact read_put _ _ _⟩⟩
    all_goals simp (disch := decide) only [z,y,u,write,stored,phase,setReg,wordRegs,read_put_other,
      read_put,g.packet,g.stop,g.pos,List.length_append,List.length_singleton]
  · rw [jumped,if_pos (by simp [ok])] at four
    refine ⟨_,(((path.append one).append two.1).append three.1).append four,
      ⟨⟨live.taken 78 8,len',g.low,g.high,?_,?_,?_,?_,?_⟩,by rw [if_neg ok];exact read_put _ _ _⟩⟩
    all_goals simp (disch := decide) only [z,y,u,write,stored,phase,setReg,wordRegs,read_put_other,
      read_put,g.packet,g.stop,g.pos,List.length_append,List.length_singleton]

end Quic.V3.RVBody
