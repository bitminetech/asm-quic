import Proofs.QuicOnCloseRISCV64Branch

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
def addressReg (s : RAMMachine) := write c s 32 .x7 c.g.d.conn
def lifeReg (s : RAMMachine) := write c s 36 .x5 c.g.d.selected.state

theorem stateFit (d : Data .linuxRV) (yes : d.d.v.answer ≠ 0) :
    Within ⟨d.conn+8,8⟩ d.d.b.ram ∧ (d.conn+8).toNat % 8 = 0 := by
  have fit := slotFit d yes
  simp only [Within,Region.Valid,Data.targetSlot] at fit ⊢
  have loc := disp (base := d.conn) (n := 8) (by omega)
  change (d.conn+8).toNat = d.conn.toNat+8 at loc
  omega

theorem stateValue (h : Back c t es) (yes : c.g.d.d.v.answer ≠ 0) :
    mappedBytes (mapping c.g t) (c.g.d.conn+8) 8 = c.g.d.selected.state := by
  refine Eq.trans ?_ (congrArg Fields.state (c.grants.values.2.2 yes)).symm
  apply viewEq
  intro i hi
  have hit := (stateFit c.g.d yes).1.sub (member (r := ⟨c.g.d.conn+8,8⟩) (i := i) (stateFit c.g.d yes).1.1 hi)
  let idx := (c.g.physical (atByte (c.g.d.conn+8) i)).toNat
  have prot : frozen c.g idx := .inr ⟨_,hit,rfl⟩
  have eq : c.g.s.mem[idx]? = t.mem[idx]? :=
    (frozenLaunch c idx prot).trans ((lookupKept (child c) h.run).footprint idx prot)
  exact congrArg (fun w => Option.getD w 0) eq.symm

theorem addressRun (k : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.entry 28))
    (state : s.regs.get? .x12 = some c.g.d.d.b.state)
    (off : s.regs.get? .x11 = some c.g.d.d.v.answer) :
    Route c s [ev c.g.d 28] (addressReg c s) ∧ Kept c (addressReg c s) := by
  let q := phase c s 32
  have src : q.regs.get? .x11 = some c.g.d.d.v.answer := (read_put_other _ _ _ _ (by decide)).trans off
  have dst : q.regs.get? .x12 = some c.g.d.d.b.state := (read_put_other _ _ _ _ (by decide)).trans state
  have rd : (rX_bits (.Regidx 11)).run q = .ok c.g.d.d.v.answer q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x11 _ src]
  have base : (rX_bits (.Regidx 12)).run q = .ok c.g.d.d.b.state q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x12 _ dst]
  refine quiet (i := 28) (j := 12) (fall := 32) (r := .x7)
    (op := .RTYPE (.Regidx 11,.Regidx 12,.Regidx 7,.ADD)) (by decide) rfl (by decide)
    (by decide +kernel) rfl (by intros;rfl) (by simp [scratch]) pc k ?_
  change (execute_RTYPE (.Regidx 11) (.Regidx 12) (.Regidx 7) .ADD).run q = _
  simp only [execute_RTYPE,run_bind,run_pure,rd,base];rfl

theorem lifeRun (k : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.entry 32))
    (addr : s.regs.get? .x7 = some (c.g.d.d.b.state+c.g.d.d.v.answer))
    (got : mappedBytes (mapping c.g s) (c.g.d.conn+8) 8 = c.g.d.selected.state)
    (yes : c.g.d.d.v.answer ≠ 0) :
    Route c s [ev c.g.d 32] (lifeReg c s) ∧ Kept c (lifeReg c s) := by
  let q := phase c s 36
  have good := k.phaseAt 36
  let ptr := c.g.d.d.b.state+c.g.d.d.v.answer
  have rd : (rX_bits (.Regidx 7)).run q = .ok ptr q := by
    have p : q.regs.get? .x7 = some ptr := (read_put_other _ _ _ _ (by decide)).trans addr
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ p]
  refine ⟨tick (i := 32) (t := setReg q .x5 (c.g.d.selected.state)) 13 (by decide) rfl
    (by decide) pc k.st 36 (by decide +kernel) _ ?_ ?_ (fun _ _ bad => by cases bad)
    ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)),
    (good.set .x5 _ (by simp [scratch])).set .PC _ (by simp [scratch])⟩
  · unfold observe ev reg;rw [addr];rfl
  · intro a n eq
    change some ((c.g.d.conn+8),8) = some (a,n) at eq
    cases eq;exact .inr ⟨yes,.inr rfl,rfl⟩
  · have fit := stateFit c.g.d yes
    have scope : canRead c.g (c.g.d.conn+8) 8 :=
      .inl ⟨.inr rfl,fit.2,.inl ⟨fit.1.2.1,fit.1.2.2⟩⟩
    have effect := loadWord (t := setReg q .x5 (c.g.d.selected.state)) c good.st 8 _
      (.Regidx 5) _ rd scope fit.2 (by
        have e : mappedBytes (mapping c.g q) (c.g.d.conn+8) 8 = c.g.d.selected.state := got
        erw [e];rfl)
    exact effect

end Quic.OnClose.RVBody
