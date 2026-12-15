import Proofs.QuicCheckEventRISCV64Return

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

open Quic.CloseTimer.RISCV64 (run_store_word wordRegs add_immediate)

theorem outWrite (c : Call) : canWrite c.g c.g.d.a.output := .inl ⟨rfl,rfl⟩

theorem linkKept (c : Call) (s : RAMMachine) (v : Address) :
    wordsAt c (patchWord s (c.g.physical c.g.d.a.output) v) (c.g.d.a.sp-8) =
      wordsAt c s (c.g.d.a.sp-8) := by
  apply mappedOther c s _ _ v (outWrite c)
  intro i hi j hj eq
  have data := member (r := c.g.d.a.result) (i := i) c.g.d.output hi
  apply c.g.d.disjoint (c.g.d.a.stack .linuxRV) (by simp) _ _ data
  change (c.g.d.a.stack .linuxRV).Contains (atByte c.g.d.a.output i)
  rw [eq,show c.g.d.a.sp-8 = atByte (base c) 8 by change c.g.d.a.sp-8 = c.g.d.a.sp-16+8;bv_omega]
  apply frameStack
  unfold atByte
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact member (r := c.g.d.a.frame) (frameValid c.g.d) (i := 8+j) (by change 8+j < 16;omega)

theorem store (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 216))
    {v : Address} (src : s.regs.get? .x5 = some v) :
    ∃ t, Route c s [save c.g.d.a 216 c.g.d.a.output 8,ev c.g.d.a 220,
      load c.g.d.a 222 (c.g.d.a.sp-8) 8,ev c.g.d.a 224,ev c.g.d.a 226] t ∧ Finished model c t v := by
  let b := phase c s 220
  let q := setReg (patchWord b (c.g.physical c.g.d.a.output) v) .PC (atByte c.g.d.a.entry 220)
  have good := h.kept.phaseAt 220
  have first : Route c s [save c.g.d.a 216 c.g.d.a.output 8] q := by
    refine tick (i := 216) (t := patchWord b (c.g.physical c.g.d.a.output) v) 66
      (by decide) rfl (by decide) pc h.kept.st 220 (by decide +kernel) _ ?_ ?_ ?_ ?_ ?_
    · unfold observe save reg;rw [h.output];rfl
    · intro a n bad;cases bad
    · intro a n eq;cases eq;exact outWrite c
    · have out : b.regs.get? .x12 = some c.g.d.a.output :=
        (read_put_other _ _ _ _ (by decide)).trans h.output
      have value : b.regs.get? .x5 = some v := (read_put_other _ _ _ _ (by decide)).trans src
      exact run_store_word (.Regidx 5) 0 (c.grants.stores _ good.st _ (outWrite c))
        c.g.d.aligned.2.2.1 (.Regidx 12) (base := c.g.d.a.output)
        (by simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg];exact run_read _ _ _ out)
        (BitVec.add_zero _)
        (by simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg];exact run_read _ _ _ value)
    · rw [wordRegs];exact read_put _ _ _
  have kept : Kept c q :=
    (good.patch _ _ (outWrite c) (fun i hi =>
      .inl (member (r := c.g.d.a.result) (i := i) c.g.d.output hi))).set .PC _ (by simp [scratch])
  let u := write c q 222 .x10 0
  have second : Route c q [ev c.g.d.a 220] u ∧ Kept c u := by
    refine quiet (i := 220) (j := 67) (fall := 222) (r := .x10) (op := .C_LI (0,.Regidx 10))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch]) (read_put _ _ _) kept ?_
    exact add_immediate 0 (.Regidx 0) (.Regidx 10) 0 rfl rfl
  have ready : Returning c v u := by
    refine ⟨second.2,?_,(linkKept c b v).trans h.lr,?_,mappedWrite c b _ _ (outWrite c)⟩
    · simp (disch := decide) only [u,q,b,phase,write,setReg,wordRegs,read_put_other,h.sp]
    · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  obtain ⟨t,last,done⟩ := exitRun ready (read_put _ _ _)
  exact ⟨_,first.append (second.1.append last),done⟩

end Quic.CheckEvent.RVBody
