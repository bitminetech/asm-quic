import Expected.QuicSetLossTimerRFCRISCV64PeriodValue
import Proofs.QuicSetLossTimerRFCRISCV64PeriodControl
import Proofs.QuicSetLossTimerRFCRISCV64DataRead
import Proofs.QuicSetLossTimerRFCRISCV64Scalar
import Proofs.QuicSetLossTimerRFCRISCV64CommitBlock

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem period_value_equal : PeriodValueExpected := by
  intro mapping base sp conn status readStatus s fallback mode off branched period read
    atPC atStatus atSP atConn cond statusRead jump fail
  have taken : Fetched base s [(atOffset base off, none, none)] branched := by
    have step := period_branch_equal mapping base status s fallback
    cases fallback <;> simp only [statusBranchOffset, BitVec.add_assoc] at step <;>
      obtain ⟨_, trace, rfl⟩ := step atPC atStatus cond.site.aligned cond.destination
        cond.site.compressed cond.stageCompressed cond.site.fetched <;>
      by_cases h : status = 0 <;>
      simpa [branched, branchAt, h, setPC, stageAt, atOffset, statusBranchOffset] using trace
  by_cases good : status = 0#64
  · have statusZero : status = (0 : Word) := good
    have branchNotTaken : decide (status ≠ (0 : Word)) = false := decide_eq_false (fun h => h good)
    have readPC : branched.regs.get? .PC = some (atOffset base (off + 2)) := by
      simp only [branched, branchAt, branchNotTaken, Bool.false_eq_true, if_false, setPC, read_put]
    have readSP : branched.regs.get? .x2 = some sp := by
      simp (disch := decide) only [branched, branchAt, branchNotTaken, Bool.false_eq_true,
        if_false, setPC, stageAt, read_put_other, atSP]
    have loaded : Fetched base branched [(atOffset base (off + 2), some (sp + 56, 8), none)] read := by
      let i : Fin 13 := if fallback then 10 else 6
      have step := data_read_equal mapping base sp branched i readStatus mode
      have grant := statusRead good
      cases fallback <;>
        simp only [i, Bool.false_eq_true, if_true, if_false, loadSite, loadPointer, BitVec.add_assoc] at step <;>
        obtain ⟨_, trace, rfl⟩ := step readPC readSP grant.fetch.aligned grant.fetch.compressed
          grant.noLanding grant.fetch.fetched grant.effective grant.mstatus grant.unprivileged grant.user
          grant.translated grant.ram grant.aligned <;>
        exact trace
    let joined := setPC (stageAt (stageAt read base (off + 6)) base (off + 8)) base (off + 8)
    have jumped : Fetched base read [(atOffset base (off + 4), none, none)] joined := by
      have step := period_jump_equal mapping base read fallback
      have grant := jump good
      cases fallback <;> simp only [statusJumpOffset, BitVec.add_assoc] at step <;>
        obtain ⟨_, trace, rfl⟩ := step (read_put _ _ _) grant.site.aligned grant.destination
          grant.site.compressed grant.stageCompressed grant.site.fetched <;>
        exact trace
    refine ⟨joined, ?_, read_put _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [periodValueTrace, good] using taken.append (loaded.append jumped)
    all_goals
      simp (disch := decide) only [joined, read, branched, branchAt, branchNotTaken, if_pos statusZero, Bool.false_eq_true, if_false, if_true, registerAt, setPC, stageAt, read_put, read_put_other,
        atSP, atConn] <;> rfl
  · have statusNonzero : status ≠ (0 : Word) := good
    have branchTaken : decide (status ≠ (0 : Word)) = true := decide_eq_true good
    let saturated := registerAt branched base (off + 8) .x10 unset
    have failurePC : branched.regs.get? .PC = some (atOffset base (off + 6)) := by
      simp only [branched, branchAt, branchTaken, if_true, setPC, read_put]
    have literal : Fetched base branched [(atOffset base (off + 6), none, none)] saturated := by
      let i : Fin 33 := if fallback then 28 else 16
      have step := scalar_equal mapping base 0 0 branched i
      have grant := fail good
      cases fallback <;> simp only [i, Bool.false_eq_true, if_true, if_false, scalarSite, BitVec.add_assoc] at step <;>
        obtain ⟨_, trace, rfl⟩ := step failurePC rfl rfl grant.aligned grant.compressed grant.fetched <;>
        exact trace
    refine ⟨saturated, ?_, read_put _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [periodValueTrace, good] using taken.append literal
    all_goals
      simp (disch := decide) only [saturated, branched, branchAt, branchTaken, if_neg statusNonzero, if_true, if_false, registerAt, setPC, stageAt, read_put, read_put_other,
        atSP, atConn] <;> rfl

end Quic.SetLossTimer.RFC9002.RISCV64
