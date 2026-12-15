import Proofs.QuicOnStreamResetRISCV64Effect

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

theorem loadWord (c : Call) (st : stable c.g s)
    (imm : BitVec 12) (rs : regidx) (rd : regidx) (pointer : Address)
    (source : (rX_bits rs).run s = .ok pointer s)
    (scope : canRead c.g (pointer+sign_extend (m := 64) imm) 8)
    (align : (pointer+sign_extend (m := 64) imm).toNat % 8 = 0)
    (dest : (wX_bits rd (mappedBytes (mapping c.g s) (pointer+sign_extend (m := 64) imm) 8)).run s =
      .ok () t) :
    (execute_LOAD imm rs rd false 8).run s = .ok (.Retire_Success ()) t := by
  obtain ⟨ram,unmasked,_⟩ := c.grants.loads s st _ 8 scope
  obtain ⟨status, mode, atStatus, mp, translation⟩ := c.grants.translation s st
  have user := (c.grants.controls s st).2.2.2.1
  have access := registerWordRead rs source unmasked status mode atStatus mp user translation ram align
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [access]
  change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [show ∀ v : Address, extend_value false v = v from
    fun v => by simp [extend_value, sign_extend, Sail.BitVec.signExtend]]
  simp only [run_bind, dest, run_pure, RETIRE_SUCCESS]


variable (c : Call)
def resultReg (s : RAMMachine) := write c s 24 .x11 c.g.d.d.v.answer
def stateReg (s : RAMMachine) := write c s 28 .x10 c.g.d.d.b.state
def eventReg (s : RAMMachine) := write c s 32 .x12 c.g.d.event
def restore (s : RAMMachine) := write c s 40 .x1 c.g.d.ret

theorem resultRegRun (k : Kept c s)
    (pc : s.regs.get? .PC = some (atByte c.g.d.entry 22))
    (sp : s.regs.get? .x2 = some c.g.d.base)
    (got : mappedBytes (mapping c.g s) c.g.d.base 8 = c.g.d.d.v.answer) :
    Route c s [ev c.g.d 22] (resultReg c s) ∧ Kept c (resultReg c s) := by
  let q := phase c s 24
  have good := k.phaseAt 24
  have rd : (rX_bits (.Regidx 2)).run q = .ok c.g.d.base q := by
    have ptr : q.regs.get? .x2 = some c.g.d.base := (read_put_other _ _ _ _ (by decide)).trans sp
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ ptr]
  refine ⟨tick (i := 22) (t := setReg q .x11 c.g.d.d.v.answer) 9 (by decide) rfl
    (by decide) pc k.st 24 (by decide +kernel) _ ?_ ?_ (fun _ _ bad => by cases bad)
    ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)),
    (good.set .x11 _ (by simp [scratch])).set .PC _ (by simp [scratch])⟩
  · unfold observe ev reg;rw [sp];rfl
  · intro a n eq
    change some (c.g.d.base,8) = some (a,n) at eq
    cases eq;exact .inl (low c).2
  · have aligned := (low c).1.1
    have fit : inside c.g.d.stack c.g.d.base 8 := by
      simpa [atByte] using c.grants.loans.localRead (i := 0) (n := 8) (by decide)
    have loc : c.g.d.base + sign_extend (m := 64) (0 : BitVec 12) = c.g.d.base := by exact BitVec.add_zero _
    have effect := loadWord (t := setReg q .x11 c.g.d.d.v.answer) c good.st 0 _ (.Regidx 11) _ rd
      (by rw [loc];exact .inr ⟨rfl,aligned,fit⟩) (by rw [loc];exact aligned) (by
        rw [loc]
        have e : mappedBytes (mapping c.g q) c.g.d.base 8 = c.g.d.d.v.answer := got
        rw [e];rfl)
    exact effect

theorem stateRegRun (k : Kept c s)
    (pc : s.regs.get? .PC = some (atByte c.g.d.entry 26))
    (sp : s.regs.get? .x2 = some c.g.d.base)
    (got : mappedBytes (mapping c.g s) (c.g.d.base+8) 8 = c.g.d.d.b.state) :
    Route c s [ev c.g.d 26] (stateReg c s) ∧ Kept c (stateReg c s) := by
  let q := phase c s 28
  have good := k.phaseAt 28
  have rd : (rX_bits (.Regidx 2)).run q = .ok c.g.d.base q := by
    have ptr : q.regs.get? .x2 = some c.g.d.base := (read_put_other _ _ _ _ (by decide)).trans sp
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ ptr]
  refine ⟨tick (i := 26) (t := setReg q .x10 c.g.d.d.b.state) 11 (by decide) rfl
    (by decide) pc k.st 28 (by decide +kernel) _ ?_ ?_ (fun _ _ bad => by cases bad)
    ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)),
    (good.set .x10 _ (by simp [scratch])).set .PC _ (by simp [scratch])⟩
  · unfold observe ev reg;rw [sp];rfl
  · intro a n eq
    change some (c.g.d.base+8,8) = some (a,n) at eq
    cases eq;exact .inl (high c).2
  · have aligned := (high c).1.1
    have fit : inside c.g.d.stack (c.g.d.base+8) 8 := by
      simpa [atByte] using c.grants.loans.localRead (i := 8) (n := 8) (by decide)
    have loc : c.g.d.base + sign_extend (m := 64) (8 : BitVec 12) = c.g.d.base+8 := rfl
    have effect := loadWord (t := setReg q .x10 c.g.d.d.b.state) c good.st 8 _ (.Regidx 10) _ rd
      (by rw [loc];exact .inr ⟨rfl,aligned,fit⟩) (by rw [loc];exact aligned) (by
        rw [loc]
        have e : mappedBytes (mapping c.g q) (c.g.d.base+8) 8 = c.g.d.d.b.state := got
        rw [e];rfl)
    exact effect

theorem eventRegRun (k : Kept c s)
    (pc : s.regs.get? .PC = some (atByte c.g.d.entry 30))
    (sp : s.regs.get? .x2 = some c.g.d.base)
    (got : mappedBytes (mapping c.g s) (c.g.d.base+16) 8 = c.g.d.event) :
    Route c s [ev c.g.d 30] (eventReg c s) ∧ Kept c (eventReg c s) := by
  let q := phase c s 32
  have good := k.phaseAt 32
  have rd : (rX_bits (.Regidx 2)).run q = .ok c.g.d.base q := by
    have ptr : q.regs.get? .x2 = some c.g.d.base := (read_put_other _ _ _ _ (by decide)).trans sp
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ ptr]
  refine ⟨tick (i := 30) (t := setReg q .x12 c.g.d.event) 13 (by decide) rfl
    (by decide) pc k.st 32 (by decide +kernel) _ ?_ ?_ (fun _ _ bad => by cases bad)
    ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)),
    (good.set .x12 _ (by simp [scratch])).set .PC _ (by simp [scratch])⟩
  · unfold observe ev reg;rw [sp];rfl
  · intro a n eq
    change some (c.g.d.base+16,8) = some (a,n) at eq
    cases eq;exact .inl (middle c).2
  · have aligned := (middle c).1.1
    have fit : inside c.g.d.stack (c.g.d.base+16) 8 := by
      simpa [atByte] using c.grants.loans.localRead (i := 16) (n := 8) (by decide)
    have loc : c.g.d.base + sign_extend (m := 64) (16 : BitVec 12) = c.g.d.base+16 := rfl
    have effect := loadWord (t := setReg q .x12 c.g.d.event) c good.st 16 _ (.Regidx 12) _ rd
      (by rw [loc];exact .inr ⟨rfl,aligned,fit⟩) (by rw [loc];exact aligned) (by
        rw [loc]
        have e : mappedBytes (mapping c.g q) (c.g.d.base+16) 8 = c.g.d.event := got
        rw [e];rfl)
    exact effect

theorem restoreRun (k : Kept c s)
    (pc : s.regs.get? .PC = some (atByte c.g.d.entry 38))
    (sp : s.regs.get? .x2 = some c.g.d.base)
    (got : mappedBytes (mapping c.g s) (c.g.d.base+24) 8 = c.g.d.ret) :
    Route c s [ev c.g.d 38] (restore c s) ∧ Kept c (restore c s) := by
  let q := phase c s 40
  have good := k.phaseAt 40
  have rd : (rX_bits (.Regidx 2)).run q = .ok c.g.d.base q := by
    have ptr : q.regs.get? .x2 = some c.g.d.base := (read_put_other _ _ _ _ (by decide)).trans sp
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ ptr]
  refine ⟨tick (i := 38) (t := setReg q .x1 c.g.d.ret) 16 (by decide) rfl
    (by decide) pc k.st 40 (by decide +kernel) _ ?_ ?_ (fun _ _ bad => by cases bad)
    ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)),
    (good.set .x1 _ (by simp [scratch])).set .PC _ (by simp [scratch])⟩
  · unfold observe ev reg;rw [sp];rfl
  · intro a n eq
    change some (c.g.d.base+24,8) = some (a,n) at eq
    cases eq;exact .inl (top c).2
  · have aligned := (top c).1.1
    have fit : inside c.g.d.stack (c.g.d.base+24) 8 := by
      simpa [atByte] using c.grants.loans.localRead (i := 24) (n := 8) (by decide)
    have loc : c.g.d.base + sign_extend (m := 64) (24 : BitVec 12) = c.g.d.base+24 := rfl
    have effect := loadWord (t := setReg q .x1 c.g.d.ret) c good.st 24 _ (.Regidx 1) _ rd
      (by rw [loc];exact .inr ⟨rfl,aligned,fit⟩) (by rw [loc];exact aligned) (by
        rw [loc]
        have e : mappedBytes (mapping c.g q) (c.g.d.base+24) 8 = c.g.d.ret := got
        rw [e];rfl)
    exact effect

end Quic.OnStreamReset.RVBody
