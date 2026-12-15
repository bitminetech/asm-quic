import Expected.QuicSetLossTimerRFCRISCV64AntiAck
import Proofs.QuicSetLossTimerRFCRISCV64CreditSteps
import Proofs.QuicSetLossTimerRFCRISCV64AckSentinel
import Proofs.QuicSetLossTimerRFCRISCV64CommitBlock

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem anti_ack_equal : AntiAckExpected := by
  intro mapping base conn status mode s ack read sentinel t pc connReg readGrant sentinelGrant branchGrant
  have readStep : Fetched base s [(atOffset base 270, some (conn + 856, 8), none)] read :=
    credit_steps_equal.1 mapping base conn status mode s 5 pc connReg readGrant
  have litPC : read.regs.get? .PC = some (atOffset base 274) := read_put _ _ _
  obtain ⟨_, litStep, rfl⟩ := ack_sentinel_equal mapping base read litPC sentinelGrant.aligned
    sentinelGrant.compressed sentinelGrant.fetched
  have leftRaw : (stageAt sentinel base 280).regs.get? .x5 = some ack := by
    simp (disch := decide) only [sentinel, read, registerAt, setPC, stageAt, read_put_other, read_put]
  have rightRaw : (stageAt sentinel base 280).regs.get? .x6 = some unset := by
    simp (disch := decide) only [sentinel, registerAt, setPC, stageAt, read_put_other, read_put]
  have left : (rX_bits (.Regidx 5)).run (stageAt sentinel base 280) = .ok ack (stageAt sentinel base 280) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x5 _ leftRaw
  have right : (rX_bits (.Regidx 6)).run (stageAt sentinel base 280) = .ok unset (stageAt sentinel base 280) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x6 _ rightRaw
  have jump := credit_steps_equal.2 mapping base ack unset sentinel 6 (read_put _ _ _) left right branchGrant
  have decision : (ack != unset) = decide (ack ≠ unset) := by
    by_cases h : ack = unset
    · simp [h]
    · have v : (ack != unset) = true := bne_iff_ne.mpr h
      rw [v, decide_eq_true h]
  have last : Fetched base sentinel [(atOffset base 276, none, none)] t := by
    simpa only [t, creditBranchSite, takeBranch, decision] using jump
  refine ⟨readStep.append (litStep.append last), ?_⟩
  by_cases h : ack ≠ unset
  · have taken := decide_eq_true h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp (disch := decide) only [t, sentinel, read, branchAt, taken, if_true, if_pos h,
      registerAt, stageAt, setPC, read_put, read_put_other, connReg] <;> rfl
  · have untaken := decide_eq_false h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp (disch := decide) only [t, sentinel, read, branchAt, untaken,
      Bool.false_eq_true, if_false, if_neg h, registerAt, stageAt, setPC, read_put,
      read_put_other, connReg] <;> rfl

end Quic.SetLossTimer.RFC9002.RISCV64
