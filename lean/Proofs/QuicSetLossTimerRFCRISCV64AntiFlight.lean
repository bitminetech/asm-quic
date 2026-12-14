import Expected.QuicSetLossTimerRFCRISCV64AntiFlight
import Proofs.QuicSetLossTimerRFCRISCV64Scalar
import Proofs.QuicSetLossTimerRFCRISCV64Branch
import Proofs.QuicSetLossTimerRFCRISCV64CreditSteps
import Proofs.QuicSetLossTimerRFCRISCV64CommitBlock

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem anti_flight_equal : AntiFlightExpected := by
  intro mapping base app previous status mode s flight sentinel previousGate read flightGate t
    pc atPrevious appReg makeSentinel checkPrevious readGrant branchGrant
  have atPC := pc
  have init : Fetched base s [(atOffset base 236, none, none)] sentinel := by
    have step := scalar_equal mapping base 0 0 s 23 atPC
    simp only [scalarSite, BitVec.add_assoc] at step
    obtain ⟨_, trace, rfl⟩ := step rfl rfl makeSentinel.aligned makeSentinel.compressed makeSentinel.fetched
    exact trace
  have lookPrevious : Fetched base sentinel [(atOffset base 238, none, none)] previousGate := by
    have l : (stageAt sentinel base 242).regs.get? .x19 = some previous := by
      simp (disch := decide) only [sentinel, registerAt, setPC, stageAt, read_put_other, atPrevious]
    have r : (stageAt sentinel base 242).regs.get? .x5 = some unset := by
      simp (disch := decide) only [sentinel, registerAt, setPC, stageAt, read_put_other, read_put]
    have lhs : (rX_bits (.Regidx 19)).run (stageAt sentinel base 242) = .ok previous (stageAt sentinel base 242) := by
      simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x19 _ l
    have rhs : (rX_bits (.Regidx 5)).run (stageAt sentinel base 242) = .ok unset (stageAt sentinel base 242) := by
      simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x5 _ r
    have step := branch_equal mapping base previous unset sentinel 11 (read_put _ _ _)
    simp only [branchSite, BitVec.add_assoc] at step
    obtain ⟨_, trace, rfl⟩ := step lhs rhs checkPrevious.site.aligned checkPrevious.destination
      checkPrevious.site.compressed checkPrevious.stageCompressed checkPrevious.noLanding checkPrevious.site.fetched
    by_cases h : previous = unset <;>
      simpa [previousGate, branchAt, takeBranch, h, setPC, stageAt, atOffset] using trace
  have first := init.append lookPrevious
  by_cases armed : previous ≠ unset
  · have taken := decide_eq_true armed
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [antiFlightTrace, t, armed] using first
    all_goals simp (disch := decide) only [t, previousGate, sentinel, branchAt, taken, if_true,
      if_pos armed, Or.inl armed, true_or, registerAt, setPC, stageAt, read_put, read_put_other,
      atPrevious, appReg] <;> rfl
  · have previousUnset := Classical.byContradiction armed
    have untaken := decide_eq_false armed
    have readPC : previousGate.regs.get? .PC = some (atOffset base 242) := by
      simp only [previousGate, branchAt, untaken, Bool.false_eq_true, if_false, setPC, read_put]
    have readPtr : previousGate.regs.get? .x20 = some app := by
      simp (disch := decide) only [previousGate, branchAt, untaken, Bool.false_eq_true, if_false,
        sentinel, registerAt, setPC, stageAt, read_put_other, appReg]
    have flightRead : Fetched base previousGate [(atOffset base 242, some (app + 488, 8), none)] read :=
      credit_steps_equal.1 mapping base app status mode previousGate 4 readPC readPtr (readGrant previousUnset)
    have value : (stageAt read base 250).regs.get? .x5 = some flight := by
      simp (disch := decide) only [read, registerAt, setPC, stageAt, read_put_other, read_put]
    have source : (rX_bits (.Regidx 5)).run (stageAt read base 250) = .ok flight (stageAt read base 250) := by
      simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x5 _ value
    have branch := credit_steps_equal.2 mapping base flight 0 read 5 (read_put _ _ _) source rfl
      (branchGrant previousUnset)
    have decision : (flight != 0) = decide (flight ≠ 0) := by
      by_cases h : flight = 0
      · simp [h]
      · have v : (flight != 0) = true := bne_iff_ne.mpr h
        rw [v, decide_eq_true h]
    have flightBranch : Fetched base read [(atOffset base 246, none, none)] flightGate := by
      simpa only [flightGate, creditBranchSite, takeBranch, decision] using branch
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [antiFlightTrace, t, armed, previousUnset] using first.append (flightRead.append flightBranch)
    all_goals
      by_cases h : flight ≠ 0
      · have tested := decide_eq_true h
        simp (disch := decide) only [t, flightGate, previousGate, read, sentinel, branchAt, tested,
          untaken, if_true, Bool.false_eq_true, if_false, if_neg armed, if_pos (Or.inr h),
          registerAt, setPC, stageAt, read_put, read_put_other, atPrevious, appReg] <;> rfl
      · have tested := decide_eq_false h
        have neither : ¬ (previous ≠ unset ∨ flight ≠ 0) := fun e => e.elim armed h
        simp (disch := decide) only [t, flightGate, previousGate, read, sentinel, branchAt, tested,
          untaken, Bool.false_eq_true, if_false, if_neg armed, if_neg neither, registerAt,
          setPC, stageAt, read_put, read_put_other, atPrevious, appReg] <;> rfl

end Quic.SetLossTimer.RFC9002.RISCV64
