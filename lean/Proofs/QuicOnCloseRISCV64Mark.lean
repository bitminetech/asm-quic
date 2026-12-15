import Proofs.QuicOnCloseRISCV64Gate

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

open Quic.Lookup.RVBody (viewEq)
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

variable (c : Call)
def mark (w : Address) := w ||| 1024
def flagReg (s : RAMMachine) := write c s 46 .x5 (c.g.d.flags c.g.d.d.v.answer)
def markReg (s : RAMMachine) := write c s 50 .x5 (mark (c.g.d.flags c.g.d.d.v.answer))
def writeFlag (s : RAMMachine) := setReg (patchWord (phase c s 54) (c.g.physical c.g.d.flagAddr)
  (mark (c.g.d.flags c.g.d.d.v.answer))) .PC (atByte c.g.d.entry 54)

theorem flagRun (k : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.entry 42))
    (addr : s.regs.get? .x7 = some (c.g.d.d.b.state+c.g.d.d.v.answer))
    (got : mappedBytes (mapping c.g s) c.g.d.flagAddr 8 = c.g.d.flags c.g.d.d.v.answer)
    (yes : c.g.d.d.v.answer ≠ 0) :
    Route c s [ev c.g.d 42] (flagReg c s) ∧ Kept c (flagReg c s) := by
  let q := phase c s 46
  have good := k.phaseAt 46
  let ptr := c.g.d.d.b.state+c.g.d.d.v.answer
  have rd : (rX_bits (.Regidx 7)).run q = .ok ptr q := by
    have p : q.regs.get? .x7 = some ptr := (read_put_other _ _ _ _ (by decide)).trans addr
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ p]
  refine ⟨tick (i := 42) (t := setReg q .x5 (c.g.d.flags c.g.d.d.v.answer)) 16 (by decide) rfl
    (by decide) pc k.st 46 (by decide +kernel) _ ?_ ?_ (fun _ _ bad => by cases bad)
    ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)),
    (good.set .x5 _ (by simp [scratch])).set .PC _ (by simp [scratch])⟩
  · unfold observe ev reg;rw [addr];rfl
  · intro a n eq
    change some (c.g.d.flagAddr,8) = some (a,n) at eq
    cases eq;exact .inr ⟨yes,.inl rfl,rfl⟩
  · have fit := flagsFit c.g.d yes
    have scope : canRead c.g c.g.d.flagAddr 8 :=
      .inl ⟨.inr rfl,fit.2,.inl ⟨fit.1.2.1,fit.1.2.2⟩⟩
    have effect := loadWord (t := setReg q .x5 (c.g.d.flags c.g.d.d.v.answer)) c good.st 72 _
      (.Regidx 5) _ rd scope fit.2 (by
        have e : mappedBytes (mapping c.g q) c.g.d.flagAddr 8 = c.g.d.flags c.g.d.d.v.answer := got
        erw [e];rfl)
    exact effect

theorem markRun (k : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.entry 46))
    (old : s.regs.get? .x5 = some (c.g.d.flags c.g.d.d.v.answer)) :
    Route c s [ev c.g.d 46] (markReg c s) ∧ Kept c (markReg c s) := by
  let q := phase c s 50
  have get : q.regs.get? .x5 = some (c.g.d.flags c.g.d.d.v.answer) :=
    (read_put_other _ _ _ _ (by decide)).trans old
  have rd : (rX_bits (.Regidx 5)).run q = .ok (c.g.d.flags c.g.d.d.v.answer) q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ get]
  refine quiet (i := 46) (j := 17) (fall := 50) (r := .x5)
    (op := .ITYPE (1024,.Regidx 5,.Regidx 5,.ORI)) (by decide) rfl (by decide)
    (by decide +kernel) rfl (by intros;rfl) (by simp [scratch]) pc k ?_
  change (execute_ITYPE 1024 (.Regidx 5) (.Regidx 5) .ORI).run q = _
  simp only [execute_ITYPE,run_bind,rd,run_pure];rfl

theorem flagWrite (yes : c.g.d.d.v.answer ≠ 0) : canWrite c.g c.g.d.flagAddr :=
  ⟨(flagsFit c.g.d yes).2,.inr ⟨yes,rfl⟩⟩

theorem writeFlagRun (k : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.entry 50))
    (addr : s.regs.get? .x7 = some (c.g.d.d.b.state+c.g.d.d.v.answer))
    (val : s.regs.get? .x5 = some (mark (c.g.d.flags c.g.d.d.v.answer)))
    (yes : c.g.d.d.v.answer ≠ 0) (active : c.g.d.active) :
    Route c s [ev c.g.d 50] (writeFlag c s) ∧ Kept c (writeFlag c s) := by
  let q := phase c s 54
  let ptr := c.g.d.d.b.state+c.g.d.d.v.answer
  let x := mark (c.g.d.flags c.g.d.d.v.answer)
  have src : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans val
  have dst : q.regs.get? .x7 = some ptr := (read_put_other _ _ _ _ (by decide)).trans addr
  have rd : (rX_bits (.Regidx 5)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ src]
  have base : (rX_bits (.Regidx 7)).run q = .ok ptr q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x7 _ dst]
  have good := k.phaseAt 54
  have ok := flagWrite c yes
  refine ⟨tick (i := 50) (t := patchWord q (c.g.physical c.g.d.flagAddr) x)
    18 (by decide) rfl (by decide) pc k.st 54 (by decide +kernel) _
    ?_ (fun _ _ bad => by cases bad) ?_ ?_ ?_,?_⟩
  · unfold observe ev reg;rw [addr];rfl
  · intro a n eq
    change some (c.g.d.flagAddr,8) = some (a,n) at eq
    cases eq;exact .inr ⟨yes,.inl rfl,rfl⟩
  · exact run_store_word (.Regidx 5) 72 (c.grants.stores _ good.st _ ok) ok.1
      (.Regidx 7) (base := ptr) base rfl rd
  · rw [wordRegs];exact read_put _ _ _
  · exact (good.patch _ x ok (fun i hi => .inr ⟨active,.inr (by
      have valid := (slotFit c.g.d yes).1.1
      change c.g.d.targetSlot.Contains (atByte (atByte c.g.d.conn 72) i)
      unfold atByte
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact member (r := c.g.d.targetSlot) valid (i := 72 + i) (by change 72 + i < 2520;omega))⟩)).set .PC _ (by simp [scratch])

end Quic.OnClose.RVBody
