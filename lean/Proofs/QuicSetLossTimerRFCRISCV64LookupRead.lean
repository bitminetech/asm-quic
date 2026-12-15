import Expected.QuicSetLossTimerRFCRISCV64LookupRead
import Proofs.QuicSetLossTimerRFCRISCV64Scalar
import Proofs.QuicSetLossTimerRFCRISCV64DataRead
import Proofs.QuicSetLossTimerRFCRISCV64CommitBlock

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem lookup_read_equal : LookupReadExpected := by
  intro mapping base sp conn index s scratchStatus deadlineStatus scratchMode deadlineMode
    offset readResult addressed address candidate loaded atPC atSP atConn scratch scratchGrant
    addGrant deadlineGrant
  have readOffset : Fetched base s [(atOffset base 32, some (sp + 56, 8), none)] readResult := by
    have step := data_read_equal mapping base sp s 0 scratchStatus scratchMode
    simp only [loadSite, loadPointer, BitVec.add_assoc] at step
    obtain ⟨_, trace, rfl⟩ := step atPC atSP scratchGrant.fetch.aligned
      scratchGrant.fetch.compressed scratchGrant.noLanding scratchGrant.fetch.fetched
      scratchGrant.effective scratchGrant.mstatus scratchGrant.unprivileged scratchGrant.user
      scratchGrant.translated scratchGrant.ram scratchGrant.aligned
    change Fetched base s [(atOffset base 32, some (sp + 56, 8), none)]
      (registerAt s base 34 .x10 (mappedBytes mapping (sp + 56) 8)) at trace
    rw [scratch] at trace
    exact trace
  have added : Fetched base readResult [(atOffset base 34, none, none)] addressed := by
    have lhsRegister : (stageAt readResult base 36).regs.get? .x10 = some offset := by
      simp (disch := decide) only [readResult, registerAt, setPC, stageAt, read_put_other, read_put]
    have rhsRegister : (stageAt readResult base 36).regs.get? .x9 = some conn := by
      simp (disch := decide) only [readResult, registerAt, setPC, stageAt, read_put_other, atConn]
    have lhs : (rX_bits (.Regidx 10)).run (stageAt readResult base 36) =
        .ok offset (stageAt readResult base 36) := by
      simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x10 _ lhsRegister
    have rhs : (rX_bits (.Regidx 9)).run (stageAt readResult base 36) =
        .ok conn (stageAt readResult base 36) := by
      simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x9 _ rhsRegister
    have step := scalar_equal mapping base offset conn readResult 1
    simp only [scalarSite, BitVec.add_assoc] at step
    obtain ⟨_, trace, rfl⟩ := step (read_put _ _ _) lhs rhs addGrant.aligned
      addGrant.compressed addGrant.fetched
    exact trace
  have readDeadline : Fetched base addressed [(atOffset base 36, some (address, 8), none)] loaded := by
    have nextEq : (base + BitVec.ofNat 64 36) + BitVec.ofNat 64 4 = atOffset base 40 := by
      rw [BitVec.add_assoc]
      rfl
    have step := data_read_equal mapping base (offset + conn) addressed 1 deadlineStatus deadlineMode
    simp only [loadSite, loadPointer] at step
    rw [nextEq] at step
    have pointer : addressed.regs.get? .x10 = some (offset + conn) := by
      simp (disch := decide) only [addressed, registerAt, setPC, read_put_other, read_put]
    obtain ⟨_, trace, rfl⟩ := step (read_put _ _ _) pointer
      deadlineGrant.fetch.aligned deadlineGrant.fetch.compressed deadlineGrant.noLanding
      deadlineGrant.fetch.fetched deadlineGrant.effective deadlineGrant.mstatus
      deadlineGrant.unprivileged deadlineGrant.user deadlineGrant.translated deadlineGrant.ram
      deadlineGrant.aligned
    exact trace
  refine ⟨readOffset.append (added.append readDeadline), read_put _ _ _, ?_, ?_, ?_, ?_, ?_, rfl⟩
  all_goals simp (disch := decide) only [loaded, addressed, readResult, registerAt, setPC, stageAt,
    read_put, read_put_other, atSP, atConn]

end Quic.SetLossTimer.RFC9002.RISCV64
