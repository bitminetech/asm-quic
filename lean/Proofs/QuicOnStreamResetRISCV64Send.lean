import Proofs.QuicOnStreamResetRISCV64Branch
import Proofs.QuicOnStreamResetRISCV64Dispatch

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
set_option maxHeartbeats 3500000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}

open Quic.Lookup.RVBody (scratch viewEq)
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

variable (c : Call)
open Quic.Lookup.RVBody (move_into)
open Quic.CloseTimer.RISCV64 (jump_link)

theorem resetTarget : c.g.d.reset.actualEntry = (Linked.cleanup .linuxRV).dest + 0 := by
  rw [c.g.d.reset.entryIdentity,c.g.d.resetOrigin,c.g.d.reset.elfFixed (Or.inr (Or.inr rfl))]

theorem resetLink : c.g.d.buffers.ret = atByte c.g.d.entry 38 := by
  change atByte c.g.d.reset.actualCall 4 = _
  rw [resetCall];change c.g.d.entry+34+4 = _;rw [BitVec.add_assoc];rfl

theorem resetStack : c.g.d.buffers.sp = c.g.d.base := BitVec.sub_zero _

def argOffset (s : RAMMachine) := write c s 30 .x11 c.g.d.base
def argError (s : RAMMachine) := write c s 34 .x12 (c.g.d.event+24)
def resetJump (s : RAMMachine) :=
  setReg (setReg (setReg (phase c s 38)
    .nextPC c.g.d.reset.actualEntry) .x1 c.g.d.buffers.ret) .PC c.g.d.reset.actualEntry
def send (s : RAMMachine) := resetJump c (argError c (eventReg c (argOffset c (stateReg c s))))
def sendTrace := [26,28,30,32,34].map (ev c.g.d)

theorem argOffsetRun (h : Kept c s)
    (pc : s.regs.get? .PC = some (atByte c.g.d.entry 28))
    (sp : s.regs.get? .x2 = some c.g.d.base) :
    Route c s [ev c.g.d 28] (argOffset c s) ∧ Kept c (argOffset c s) := by
  let q := phase c s 30
  have rd : (rX_bits (.Regidx 2)).run q = .ok c.g.d.base q := by
    have got : q.regs.get? .x2 = some c.g.d.base := (read_put_other _ _ _ _ (by decide)).trans sp
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  refine quiet (c := c) (i := 28) (j := 12) (fall := 30) (r := .x11)
    (op := .C_MV (.Regidx 11,.Regidx 2)) (by decide) rfl
    (by decide) (by decide +kernel) rfl (by intro pc a b;rfl) (by simp [scratch]) pc h ?_
  exact move_into (.Regidx 2) (.Regidx 11) _ rd rfl

theorem argErrorRun (h : Kept c s)
    (pc : s.regs.get? .PC = some (atByte c.g.d.entry 32))
    (code : s.regs.get? .x12 = some c.g.d.event) :
    Route c s [ev c.g.d 32] (argError c s) ∧ Kept c (argError c s) := by
  let q := phase c s 34
  have rd : (rX_bits (.Regidx 12)).run q = .ok c.g.d.event q := by
    have got : q.regs.get? .x12 = some c.g.d.event := (read_put_other _ _ _ _ (by decide)).trans code
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  refine quiet (c := c) (i := 32) (j := 14) (fall := 34) (r := .x12)
    (op := .C_ADDI (24,.Regidx 12)) (by decide) rfl
    (by decide) (by decide +kernel) rfl (by intro pc a b;rfl) (by simp [scratch]) pc h ?_
  exact add_immediate 24 (.Regidx 12) (.Regidx 12) _ rd rfl

theorem linkedRun (h : Kept c s)
    (pc : s.regs.get? .PC = some (atByte c.g.d.entry 34)) :
    Route c s [ev c.g.d 34] (resetJump c s) ∧ Kept c (resetJump c s) := by
  let q := phase c s 38
  have kept := h.phaseAt 38
  have dest : atByte c.g.d.entry 34 + (46 : BitVec 21).signExtend 64 = c.g.d.reset.actualEntry := by
    rw [resetTarget c,← c.g.d.pc,c.g.d.l.entryIdentity,c.g.d.origin,c.g.d.l.elfFixed (Or.inr (Or.inr rfl))]
    decide +kernel
  refine ⟨tick (i := 34) (t := setReg (setReg q .nextPC c.g.d.reset.actualEntry) .x1
    c.g.d.buffers.ret) 15 (by decide) rfl (by decide) pc h.st 38 (by decide +kernel)
    c.g.d.reset.actualEntry rfl (by intro a n bad;cases bad) (by intro a n bad;cases bad) ?_ ?_,?_⟩
  · have atQ : q.regs.get? .PC = some (atByte c.g.d.entry 34) :=
      (read_put_other _ _ _ _ (by decide)).trans pc
    have effect := jump_link 46 _ (atByte c.g.d.entry 38) atQ (read_put _ _ _)
      (by rw [dest,resetTarget c];decide +kernel) (c.grants.controls _ kept.st).2.2.2.2.1
    rw [dest,← resetLink] at effect
    exact effect
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (((kept.set .nextPC _ (by simp [scratch])).set .x1 _ (by simp)).set
      .PC _ (by simp [scratch]))

theorem unchanged (h : Back c t es) (i : Nat) (hi : frozen c.g i) :
    c.g.s.mem[i]? = t.mem[i]? :=
  (frozenLaunch c i hi).trans ((lookupKept (child c) h.run).footprint i hi)

theorem mappedEq {s t : RAMMachine} (eq : s.mem = t.mem) :
    mapping c.g s = mapping c.g t := by
  have same : mappedRead c.g.physical s = mappedRead c.g.physical t := by
    funext v
    simp only [mappedRead,eq]
  simp only [mapping,resident,Lookup.RVBody.mapping,same]

theorem sendRun (h : Back c t es) (p : Tested c t s) (yes : c.g.d.d.v.answer ≠ 0) :
    Route c s (sendTrace c) (send c s) ∧ Kept c (send c s) ∧
    Arrival c.g.d c.g.physical (resetSeal c.g) (send c s) := by
  have pc := p.pc
  rw [branchSite,if_neg yes] at pc
  have sp := p.ptr
  obtain ⟨a,k1⟩ := stateRegRun c p.kept pc sp (by rw [mappedEq c p.mem];exact savedState c h)
  obtain ⟨b,k2⟩ := argOffsetRun c k1 (read_put _ _ _) (by
    simp (disch := decide) only [stateReg,write,phase,setReg,read_put_other,sp])
  have ptr : (argOffset c (stateReg c s)).regs.get? .x2 = some c.g.d.base := by
    simp (disch := decide) only [argOffset,stateReg,write,phase,setReg,read_put_other,sp]
  obtain ⟨d,k3⟩ := eventRegRun c k2 (read_put _ _ _) ptr (by
    rw [mappedEq c (show (argOffset c (stateReg c s)).mem = t.mem from p.mem)]
    exact savedEvent c h)
  obtain ⟨e,k4⟩ := argErrorRun c k3 (read_put _ _ _)
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  obtain ⟨g,k5⟩ := linkedRun c k4 (read_put _ _ _)
  refine ⟨.cons a (.cons b (.cons d (.cons e g))),k5,read_put _ _ _,?_,?_,?_,?_,
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),?_,?_⟩
  case refine_5 =>
    rw [resetStack,c.grants.loans.baseNat]
    have align : c.g.d.d.b.low.toNat % 16 = 0 := c.g.d.d.valid.aligned.2.2
    change (c.g.d.d.b.low.toNat+16)%16 = 0
    omega
  case refine_6 =>
    apply c.grants.services _ k5.st
    intro i hi
    exact (unchanged c h i hi).trans (congrArg (fun m => m[i]?) p.mem.symm)
  all_goals
    simp (disch := decide) only [send,resetJump,argError,argOffset,stateReg,eventReg,write,phase,setReg,
      read_put,read_put_other,sp,resetStack,Data.buffers,outputEq]
  all_goals first | rfl | exact congrArg some (BitVec.sub_zero _).symm

end Quic.OnStreamReset.RVBody
