import Proofs.QuicOnCloseRISCV64Reason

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

open Quic.Lookup.RVBody (viewEq move_into)
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

variable (c : Call)
def slotArg (s : RAMMachine) := write c s 60 .x10 c.g.d.conn
theorem slotArgRun (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.entry 58))
    (v : s.regs.get? .x7 = some c.g.d.conn) :
    Route c s [ev c.g.d 58] (slotArg c s) ∧ Kept c (slotArg c s) := by
  let q := phase c s 60
  have rd : (rX_bits (.Regidx 7)).run q = .ok c.g.d.conn q := by
    have got : q.regs.get? .x7 = some c.g.d.conn := (read_put_other _ _ _ _ (by decide)).trans v
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  refine quiet (i := 58) (j := 21) (fall := 60) (r := .x10)
    (op := .C_MV (.Regidx 10,.Regidx 7)) (by decide) rfl (by decide)
    (by decide +kernel) rfl (by intros;rfl) (by simp [scratch]) pc h ?_
  exact move_into (.Regidx 7) (.Regidx 10) _ rd rfl

def clockArg (s : RAMMachine) := write c s 64 .x11 c.g.d.clock
theorem clockArgRun (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.entry 60))
    (v : s.regs.get? .x12 = some c.g.d.d.b.state) :
    Route c s [ev c.g.d 60] (clockArg c s) ∧ Kept c (clockArg c s) := by
  let q := phase c s 64
  have rd : (rX_bits (.Regidx 12)).run q = .ok c.g.d.d.b.state q := by
    have got : q.regs.get? .x12 = some c.g.d.d.b.state := (read_put_other _ _ _ _ (by decide)).trans v
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  refine quiet (i := 60) (j := 22) (fall := 64) (r := .x11)
    (op := .ITYPE (208,.Regidx 12,.Regidx 11,.ADDI)) (by decide) rfl (by decide)
    (by decide +kernel) rfl (by intros;rfl) (by simp [scratch]) pc h ?_
  exact add_immediate 208 (.Regidx 12) (.Regidx 11) _ rd rfl

def errorArg (s : RAMMachine) := write c s 68 .x12 c.g.d.codeWord
theorem errorArgRun (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.entry 66))
    (v : s.regs.get? .x12 = some c.g.d.event) :
    Route c s [ev c.g.d 66] (errorArg c s) ∧ Kept c (errorArg c s) := by
  let q := phase c s 68
  have rd : (rX_bits (.Regidx 12)).run q = .ok c.g.d.event q := by
    have got : q.regs.get? .x12 = some c.g.d.event := (read_put_other _ _ _ _ (by decide)).trans v
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  refine quiet (i := 66) (j := 24) (fall := 68) (r := .x12)
    (op := .C_ADDI (24,.Regidx 12)) (by decide) rfl (by decide)
    (by decide +kernel) rfl (by intros;rfl) (by simp [scratch]) pc h ?_
  exact add_immediate 24 (.Regidx 12) (.Regidx 12) _ rd rfl

def reasonArg (s : RAMMachine) := write c s 70 .x13 c.g.d.base
theorem reasonArgRun (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.entry 68))
    (v : s.regs.get? .x2 = some c.g.d.base) :
    Route c s [ev c.g.d 68] (reasonArg c s) ∧ Kept c (reasonArg c s) := by
  let q := phase c s 70
  have rd : (rX_bits (.Regidx 2)).run q = .ok c.g.d.base q := by
    have got : q.regs.get? .x2 = some c.g.d.base := (read_put_other _ _ _ _ (by decide)).trans v
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  refine quiet (i := 68) (j := 25) (fall := 70) (r := .x13)
    (op := .C_MV (.Regidx 13,.Regidx 2)) (by decide) rfl (by decide)
    (by decide +kernel) rfl (by intros;rfl) (by simp [scratch]) pc h ?_
  exact move_into (.Regidx 2) (.Regidx 13) _ rd rfl

def requestArg (s : RAMMachine) := write c s 66 .x12 c.g.d.event
theorem requestArgRun (k : Kept c s)
    (pc : s.regs.get? .PC = some (atByte c.g.d.entry 64))
    (sp : s.regs.get? .x2 = some c.g.d.base)
    (got : mappedBytes (mapping c.g s) (c.g.d.base+16) 8 = c.g.d.event) :
    Route c s [ev c.g.d 64] (requestArg c s) ∧ Kept c (requestArg c s) := by
  let q := phase c s 66
  have good := k.phaseAt 66
  have rd : (rX_bits (.Regidx 2)).run q = .ok c.g.d.base q := by
    have ptr : q.regs.get? .x2 = some c.g.d.base := (read_put_other _ _ _ _ (by decide)).trans sp
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ ptr]
  refine ⟨tick (i := 64) (t := setReg q .x12 c.g.d.event) 23 (by decide) rfl
    (by decide) pc k.st 66 (by decide +kernel) _ ?_ ?_ (fun _ _ bad => by cases bad)
    ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)),
    (good.set .x12 _ (by simp [scratch])).set .PC _ (by simp [scratch])⟩
  · unfold observe ev reg;rw [sp];rfl
  · intro a n eq
    change some (c.g.d.base+16,8) = some (a,n) at eq
    cases eq;exact .inl (savedEvent c).2
  · have aligned := (savedEvent c).1.1
    have fit : inside c.g.d.stack (c.g.d.base+16) 8 := by
      simpa [atByte] using c.grants.loans.localRead (i := 16) (n := 8) (by decide)
    have loc : c.g.d.base + sign_extend (m := 64) (16 : BitVec 12) = c.g.d.base+16 := rfl
    have effect := loadWord (t := setReg q .x12 c.g.d.event) c good.st 16 _ (.Regidx 12) _ rd
      (by rw [loc];exact .inr ⟨rfl,aligned,fit⟩) (by rw [loc];exact aligned) (by
        rw [loc]
        have e : mappedBytes (mapping c.g q) (c.g.d.base+16) 8 = c.g.d.event := got
        rw [e];rfl)
    exact effect

end Quic.OnClose.RVBody
