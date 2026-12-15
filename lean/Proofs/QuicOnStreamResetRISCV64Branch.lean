import Proofs.QuicOnStreamResetRISCV64Load

noncomputable section
namespace Quic.OnStreamReset.RVBody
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

open Quic.Lookup.RVBody (scratch viewEq)
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

variable (c : Call)
def testTrace := [ev c.g.d 22,ev c.g.d 24]
def branchSite := if c.g.d.d.v.answer = 0 then 38 else 26

structure Tested (t s : RAMMachine) : Prop where
  path : Route c t (testTrace c) s
  kept : Kept c s
  pc : s.regs.get? .PC = some (atByte c.g.d.entry (branchSite c))
  ptr : s.regs.get? .x2 = some c.g.d.base
  off : s.regs.get? .x11 = some c.g.d.d.v.answer
  status : s.regs.get? .x10 = some 0
  mem : s.mem = t.mem

theorem testRun (h : Back c t es) : ∃ s, Tested c t s := by
  have abi : Lookup.RVBody.ABI (child c) t := h.run.abi
  have pc : t.regs.get? .PC = some (atByte c.g.d.entry 22) :=
    abi.1.trans (congrArg some (destination c).2)
  have sp := spAfter c h
  have status : t.regs.get? .x10 = some 0 := h.run.result.1
  obtain ⟨path,k⟩ := resultRegRun c (after c h) pc sp (resultWord c h)
  let a := resultReg c t
  let q := phase c a 26
  have f := k.phaseAt 26
  have loc : a.regs.get? .PC = some (atByte c.g.d.entry 24) := read_put _ _ _
  have got : q.regs.get? .x11 = some c.g.d.d.v.answer :=
    (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  have rd : (rX_bits (.Regidx 11)).run q = .ok c.g.d.d.v.answer q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x11 _ got]
  have rd' : (rX_bits (.Regidx 0)).run q = .ok 0 q := rfl
  by_cases ok : c.g.d.d.v.answer = 0
  · have step : Route c a [ev c.g.d 24] (setReg (phase c q 38) .PC (atByte c.g.d.entry 38)) := by
      refine tick (i := 24) (t := phase c q 38) 10 (by decide) rfl (by decide) loc k.st
        26 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
        ?_ (read_put _ _ _)
      have staged : q.regs.get? .PC = some (atByte c.g.d.entry 24) :=
        (read_put_other _ _ _ _ (by decide)).trans loc
      have delta : atByte c.g.d.entry 24 + sign_extend (m := 64) (14 : BitVec 13) =
          atByte c.g.d.entry 38 := by
        change c.g.d.entry+24#64+14#64 = c.g.d.entry+38#64;bv_omega
      have permit := permit_jump q (atByte c.g.d.entry 38) (alignedCode c (by decide))
        (c.grants.controls q f.st).2.2.2.2.1
      change (execute_BTYPE 14 (.Regidx 0) (.Regidx 11) .BEQ).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',beq_iff_eq,ok,if_true,
        run_read q .PC _ staged,delta,permit]
      all_goals rfl
    refine ⟨_,.cons path step,(f.phaseAt 38).set .PC _ (by simp [scratch]),?_,?_,?_,?_,rfl⟩
    · rw [branchSite,if_pos ok];exact read_put _ _ _
    all_goals simp (disch := decide) only [q,a,phase,resultReg,write,setReg,read_put_other,read_put,sp,status]
  · have step : Route c a [ev c.g.d 24] (setReg q .PC (atByte c.g.d.entry 26)) := by
      refine tick (i := 24) (t := q) 10 (by decide) rfl (by decide) loc k.st
        26 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
        ?_ (read_put _ _ _)
      change (execute_BTYPE 14 (.Regidx 0) (.Regidx 11) .BEQ).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',beq_iff_eq,ok,if_false]
      all_goals rfl
    refine ⟨_,.cons path step,f.set .PC _ (by simp [scratch]),?_,?_,?_,?_,rfl⟩
    · rw [branchSite,if_neg ok];exact read_put _ _ _
    all_goals simp (disch := decide) only [q,a,phase,resultReg,write,setReg,read_put_other,read_put,sp,status]

end Quic.OnStreamReset.RVBody
