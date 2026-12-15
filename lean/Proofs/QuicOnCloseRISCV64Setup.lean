import Proofs.QuicOnCloseRISCV64Prefix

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

open Quic.Lookup.RVBody (move_into)
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs jump_link)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

variable (c : Call)
def spill := setReg (patchWord (phase c (stateArg c) 10) (c.g.physical (c.g.d.base+8))
  c.g.d.d.b.state) .PC (atByte c.g.d.entry 10)
def stored := setReg (patchWord (phase c (spill c) 12) (c.g.physical (c.g.d.base+16))
  c.g.d.event) .PC (atByte c.g.d.entry 12)
def handleArg := write c (stored c) 16 .x11 (c.g.d.event+16)
def outArg := write c (handleArg c) 18 .x12 c.g.d.base

theorem spillRun (h : Kept c (stateArg c)) :
    Route c (stateArg c) [ev c.g.d 8] (spill c) ∧ Kept c (spill c) := by
  let q := phase c (stateArg c) 10
  have sp : (stateArg c).regs.get? .x2 = some c.g.d.base :=
    by simp (disch := decide) only [stateArg,eventArg,saved,start,write,phase,setReg,wordRegs,read_put,read_put_other]
  have qsp : q.regs.get? .x2 = some c.g.d.base := (read_put_other _ _ _ _ (by decide)).trans sp
  have rd : (rX_bits (.Regidx 10)).run q = .ok (c.g.d.d.b.state) q := by
    have got : q.regs.get? .x10 = some (c.g.d.d.b.state) := by
      simp (disch := decide) only [q,phase,stateArg,eventArg,saved,start,write,setReg,
        wordRegs,read_put,read_put_other,c.grants.state,c.grants.event,c.grants.link]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  have good := h.phaseAt 10
  refine ⟨tick (i := 8) (t := patchWord q (c.g.physical (c.g.d.base+8)) c.g.d.d.b.state) 4
    (by decide) (by rfl) (by decide) (read_put _ _ _) h.st
    10 (by decide +kernel) _ ?_ ?_ ?_ ?_ ?_,
    (good.spill (i := 8) (.inr (.inl rfl)) _).set .PC _ (by simp [scratch])⟩
  · unfold observe ev reg;erw [sp];rfl
  · intro a n bad;cases bad
  · intro a n eq
    change some (c.g.d.base+8,8) = some (a,n) at eq
    cases eq;exact .inl (high c).2
  · have effect := run_store_word (.Regidx 10) 8 (c.grants.stores _ good.st _ (high c).1)
      (high c).1.1 (.Regidx 2) (base := c.g.d.base)
      (by simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg];exact run_read _ _ _ qsp) rfl rd
    exact effect
  · rw [wordRegs];exact read_put _ _ _

theorem eventSpillRun (h : Kept c (spill c)) :
    Route c (spill c) [ev c.g.d 10] (stored c) ∧ Kept c (stored c) := by
  let q := phase c (spill c) 12
  have sp : (spill c).regs.get? .x2 = some c.g.d.base :=
    by simp (disch := decide) only [spill,stateArg,eventArg,saved,start,write,phase,setReg,wordRegs,read_put,read_put_other]
  have qsp : q.regs.get? .x2 = some c.g.d.base := (read_put_other _ _ _ _ (by decide)).trans sp
  have rd : (rX_bits (.Regidx 12)).run q = .ok (c.g.d.event) q := by
    have got : q.regs.get? .x12 = some (c.g.d.event) := by
      simp (disch := decide) only [q,phase,spill,stateArg,eventArg,saved,start,write,setReg,
        wordRegs,read_put,read_put_other,c.grants.state,c.grants.event,c.grants.link]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  have good := h.phaseAt 12
  refine ⟨tick (i := 10) (t := patchWord q (c.g.physical (c.g.d.base+16)) c.g.d.event) 5
    (by decide) (by rfl) (by decide) (read_put _ _ _) h.st
    12 (by decide +kernel) _ ?_ ?_ ?_ ?_ ?_,
    (good.spill (i := 16) (.inr (.inr (.inr rfl))) _).set .PC _ (by simp [scratch])⟩
  · unfold observe ev reg;erw [sp];rfl
  · intro a n bad;cases bad
  · intro a n eq
    change some (c.g.d.base+16,8) = some (a,n) at eq
    cases eq;exact .inl (savedEvent c).2
  · have effect := run_store_word (.Regidx 12) 16 (c.grants.stores _ good.st _ (savedEvent c).1)
      (savedEvent c).1.1 (.Regidx 2) (base := c.g.d.base)
      (by simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg];exact run_read _ _ _ qsp) rfl rd
    exact effect
  · rw [wordRegs];exact read_put _ _ _

theorem handleArgRun (c : Call) (h : Kept c (stored c)) :
    Route c (stored c) [ev c.g.d 12] (handleArg c) ∧ Kept c (handleArg c) := by
  let q := phase c (stored c) 16
  have rd : (rX_bits (.Regidx 12)).run q = .ok (c.g.d.event) q := by
    have got : q.regs.get? .x12 = some (c.g.d.event) := by
      simp (disch := decide) only [q,phase,stored,spill,stateArg,eventArg,saved,start,write,setReg,
        wordRegs,read_put,read_put_other,c.grants.state,c.grants.event,c.grants.link]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]

  refine quiet (c := c) (s := stored c) (i := 12) (j := 6) (fall := 16) (r := .x11)
    (op := .ITYPE (16,.Regidx 12,.Regidx 11,.ADDI)) (by decide) (by rfl)
    (by decide) (by decide +kernel) (by rfl)
    (by intro pc a b;rfl) (by simp [scratch]) (read_put _ _ _) h ?_
  exact add_immediate 16 (.Regidx 12) (.Regidx 11) _ rd rfl

theorem outArgRun (c : Call) (h : Kept c (handleArg c)) :
    Route c (handleArg c) [ev c.g.d 16] (outArg c) ∧ Kept c (outArg c) := by
  let q := phase c (handleArg c) 18
  have rd : (rX_bits (.Regidx 2)).run q = .ok (c.g.d.base) q := by
    have got : q.regs.get? .x2 = some (c.g.d.base) := by
      simp (disch := decide) only [q,phase,handleArg,stored,spill,stateArg,eventArg,saved,start,write,setReg,
        wordRegs,read_put,read_put_other,c.grants.state,c.grants.event,c.grants.link]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]

  refine quiet (c := c) (s := handleArg c) (i := 16) (j := 7) (fall := 18) (r := .x12)
    (op := .C_MV (.Regidx 12,.Regidx 2)) (by decide) (by rfl)
    (by decide) (by decide +kernel) (by rfl)
    (by intro pc a b;rfl) (by simp [scratch]) (read_put _ _ _) h ?_
  exact move_into (.Regidx 2) (.Regidx 12) _ rd rfl

theorem targetEq : c.g.d.d.b.entry = Lookup.Linked.entry .linuxRV .connection + 0 := by
  rw [← c.g.d.d.pc,c.g.d.d.l.entryIdentity,c.g.d.d.origin,c.g.d.d.l.elfFixed (Or.inr (Or.inr rfl))]

theorem destination :
    atByte c.g.d.entry 18 + (-61298 : BitVec 21).signExtend 64 = c.g.d.d.b.entry ∧
    c.g.d.d.b.ret = atByte c.g.d.entry 22 := by
  constructor
  · rw [targetEq c,← c.g.d.pc,c.g.d.l.entryIdentity,c.g.d.origin,c.g.d.l.elfFixed (Or.inr (Or.inr rfl))]
    decide +kernel
  · rw [childReturn];change c.g.d.entry + 18 + 4 = _;rw [BitVec.add_assoc];rfl

def launch :=
  setReg (setReg (setReg (phase c (outArg c) 22)
    .nextPC c.g.d.d.b.entry) .x1 (c.g.d.d.b.ret)) .PC c.g.d.d.b.entry

theorem jumpRun (h : Kept c (outArg c)) :
    Route c (outArg c) [ev c.g.d 18] (launch c) ∧ Kept c (launch c) := by
  let q := phase c (outArg c) 22
  have kept := h.phaseAt 22
  obtain ⟨dest,link⟩ := destination c
  refine ⟨tick (i := 18) (t := setReg (setReg q .nextPC c.g.d.d.b.entry) .x1
    (c.g.d.d.b.ret)) 8 (by decide) (by rfl)
    (by decide) (read_put _ _ _) h.st 22 (by decide +kernel)
    c.g.d.d.b.entry (by rfl) (by intro a n bad;cases bad)
    (by intro a n bad;cases bad) ?_ ?_,?_⟩
  · have pc : q.regs.get? .PC = some (atByte c.g.d.entry 18) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have effect := jump_link (-61298) _ (atByte c.g.d.entry 22) pc (read_put _ _ _)
      (by rw [dest,targetEq c];decide +kernel) (c.grants.controls _ kept.st).2.2.2.2.1
    rw [dest,← link] at effect
    exact effect
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (((kept.set .nextPC _ (by simp [scratch])).set .x1 _ (by simp)).set
      .PC _ (by simp [scratch]))

def beginning := [0,2,4,6,8,10,12,16,18].map (ev c.g.d)

theorem setupRun : Route c c.g.s (beginning c) (launch c) ∧ Kept c (launch c) := by
  obtain ⟨a,h₁⟩ := startRun c (initial c)
  obtain ⟨b,h₂⟩ := saveRun c h₁
  obtain ⟨d,h₃⟩ := eventArgRun c h₂
  obtain ⟨e,h₄⟩ := stateArgRun c h₃
  obtain ⟨f,h₅⟩ := spillRun c h₄
  obtain ⟨u,hu⟩ := eventSpillRun c h₅
  obtain ⟨g,h₆⟩ := handleArgRun c hu
  obtain ⟨i,h₇⟩ := outArgRun c h₆
  obtain ⟨j,h₈⟩ := jumpRun c h₇
  exact ⟨.cons a (.cons b (.cons d (.cons e (.cons f (.cons u (.cons g (.cons i j))))))),h₈⟩

end Quic.OnClose.RVBody
