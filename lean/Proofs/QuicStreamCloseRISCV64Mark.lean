import Proofs.QuicStreamCloseRISCV64Branch

noncomputable section
namespace Quic.StreamClose.RVBody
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
def addressReg (s : RAMMachine) := write c s 28 .x12 (c.g.d.d.b.state + c.g.d.d.v.answer)
def flagReg (s : RAMMachine) := write c s 30 .x11 (c.g.d.flags c.g.d.d.v.answer)
def markReg (s : RAMMachine) := write c s 34 .x11 (mark (c.g.d.flags c.g.d.d.v.answer))
def writeFlag (s : RAMMachine) := setReg (patchWord (phase c s 36) (c.g.physical c.g.d.flagAddr)
  (mark (c.g.d.flags c.g.d.d.v.answer))) .PC (atByte c.g.d.entry 36)

theorem addressRun (k : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.entry 26))
    (state : s.regs.get? .x12 = some c.g.d.d.b.state)
    (off : s.regs.get? .x11 = some c.g.d.d.v.answer) :
    Route c s [ev c.g.d 26] (addressReg c s) ∧ Kept c (addressReg c s) := by
  let q := phase c s 28
  have src : q.regs.get? .x11 = some c.g.d.d.v.answer := (read_put_other _ _ _ _ (by decide)).trans off
  have dst : q.regs.get? .x12 = some c.g.d.d.b.state := (read_put_other _ _ _ _ (by decide)).trans state
  have rd : (rX_bits (.Regidx 11)).run q = .ok c.g.d.d.v.answer q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x11 _ src]
  have base : (rX_bits (.Regidx 12)).run q = .ok c.g.d.d.b.state q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x12 _ dst]
  refine quiet (i := 26) (j := 11) (fall := 28) (r := .x12)
    (op := .C_ADD (.Regidx 12,.Regidx 11)) (by decide) rfl (by decide)
    (by decide +kernel) rfl (by intros;rfl) (by simp [scratch]) pc k ?_
  change (execute_RTYPE (.Regidx 11) (.Regidx 12) (.Regidx 12) .ADD).run q = _
  simp only [execute_RTYPE,run_bind,run_pure,rd,base];rfl

theorem flagRun (k : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.entry 28))
    (addr : s.regs.get? .x12 = some (c.g.d.d.b.state+c.g.d.d.v.answer))
    (got : mappedBytes (mapping c.g s) c.g.d.flagAddr 8 = c.g.d.flags c.g.d.d.v.answer)
    (yes : c.g.d.d.v.answer ≠ 0) :
    Route c s [ev c.g.d 28] (flagReg c s) ∧ Kept c (flagReg c s) := by
  let q := phase c s 30
  have good := k.phaseAt 30
  let ptr := c.g.d.d.b.state+c.g.d.d.v.answer
  have rd : (rX_bits (.Regidx 12)).run q = .ok ptr q := by
    have p : q.regs.get? .x12 = some ptr := (read_put_other _ _ _ _ (by decide)).trans addr
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ p]
  refine ⟨tick (i := 28) (t := setReg q .x11 (c.g.d.flags c.g.d.d.v.answer)) 12 (by decide) rfl
    (by decide) pc k.st 30 (by decide +kernel) _ ?_ ?_ (fun _ _ bad => by cases bad)
    ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)),
    (good.set .x11 _ (by simp [scratch])).set .PC _ (by simp [scratch])⟩
  · unfold observe ev reg;rw [addr];rfl
  · intro a n eq
    change some (c.g.d.flagAddr,8) = some (a,n) at eq
    cases eq;exact .inr ⟨yes,rfl,rfl⟩
  · have fit := flagsFit c.g.d yes
    have scope : canRead c.g c.g.d.flagAddr 8 :=
      .inl ⟨.inr rfl,fit.2,.inl ⟨fit.1.2.1,fit.1.2.2⟩⟩
    have effect := loadWord (t := setReg q .x11 (c.g.d.flags c.g.d.d.v.answer)) c good.st 48 _
      (.Regidx 11) _ rd scope fit.2 (by
        have e : mappedBytes (mapping c.g q) c.g.d.flagAddr 8 = c.g.d.flags c.g.d.d.v.answer := got
        erw [e];rfl)
    exact effect

theorem markRun (k : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.entry 30))
    (old : s.regs.get? .x11 = some (c.g.d.flags c.g.d.d.v.answer)) :
    Route c s [ev c.g.d 30] (markReg c s) ∧ Kept c (markReg c s) := by
  let q := phase c s 34
  have get : q.regs.get? .x11 = some (c.g.d.flags c.g.d.d.v.answer) :=
    (read_put_other _ _ _ _ (by decide)).trans old
  have rd : (rX_bits (.Regidx 11)).run q = .ok (c.g.d.flags c.g.d.d.v.answer) q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x11 _ get]
  refine quiet (i := 30) (j := 13) (fall := 34) (r := .x11)
    (op := .ITYPE (16,.Regidx 11,.Regidx 11,.ORI)) (by decide) rfl (by decide)
    (by decide +kernel) rfl (by intros;rfl) (by simp [scratch]) pc k ?_
  change (execute_ITYPE 16 (.Regidx 11) (.Regidx 11) .ORI).run q = _
  simp only [execute_ITYPE,run_bind,rd,run_pure];rfl

theorem flagWrite (yes : c.g.d.d.v.answer ≠ 0) : canWrite c.g c.g.d.flagAddr :=
  ⟨(flagsFit c.g.d yes).2,.inr ⟨yes,rfl⟩⟩

theorem storeRun (k : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.entry 34))
    (addr : s.regs.get? .x12 = some (c.g.d.d.b.state+c.g.d.d.v.answer))
    (val : s.regs.get? .x11 = some (mark (c.g.d.flags c.g.d.d.v.answer)))
    (yes : c.g.d.d.v.answer ≠ 0) :
    Route c s [ev c.g.d 34] (writeFlag c s) ∧ Kept c (writeFlag c s) := by
  let q := phase c s 36
  let ptr := c.g.d.d.b.state+c.g.d.d.v.answer
  let x := mark (c.g.d.flags c.g.d.d.v.answer)
  have src : q.regs.get? .x11 = some x := (read_put_other _ _ _ _ (by decide)).trans val
  have dst : q.regs.get? .x12 = some ptr := (read_put_other _ _ _ _ (by decide)).trans addr
  have rd : (rX_bits (.Regidx 11)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x11 _ src]
  have base : (rX_bits (.Regidx 12)).run q = .ok ptr q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x12 _ dst]
  have good := k.phaseAt 36
  have ok := flagWrite c yes
  refine ⟨tick (i := 34) (t := patchWord q (c.g.physical c.g.d.flagAddr) x)
    14 (by decide) rfl (by decide) pc k.st 36 (by decide +kernel) _
    ?_ (fun _ _ bad => by cases bad) ?_ ?_ ?_,?_⟩
  · unfold observe ev reg;rw [addr];rfl
  · intro a n eq
    change some (c.g.d.flagAddr,8) = some (a,n) at eq
    cases eq;exact .inr ⟨yes,rfl,rfl⟩
  · exact run_store_word (.Regidx 11) 48 (c.grants.stores _ good.st _ ok) ok.1
      (.Regidx 12) (base := ptr) base rfl rd
  · rw [wordRegs];exact read_put _ _ _
  · exact (good.patch _ x ok (fun i hi => .inr ⟨yes,member (r := c.g.d.changed)
      (flagsFit c.g.d yes).1.1 hi⟩)).set .PC _ (by simp [scratch])

end Quic.StreamClose.RVBody
