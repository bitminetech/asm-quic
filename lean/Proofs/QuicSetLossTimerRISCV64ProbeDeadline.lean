import Expected.QuicSetLossTimerRISCV64ProbeDeadline
import Proofs.QuicSetLossTimerArithmetic
import Proofs.QuicSetLossTimerRISCV64PeriodValue
import Proofs.QuicSetLossTimerRISCV64Origin
import Proofs.QuicSetLossTimerRISCV64Deadline
import Proofs.QuicSetLossTimerRISCV64CommitBlock

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

theorem probe_deadline_equal : ProbeDeadlineExpected := by
  intro mapping base sp conn space clock origin s fallback r kind valueStatus clockStatus originStatus
    valueMode clockMode originMode expected period valueTrace originEvents atPC atStatus atSP atConn
    atSpace visiblePeriod visibleOrigin valueGrants originGrants deadlineGrants
  have returnedWord : (if expected.1 = 0 then mappedBytes mapping (sp + 56) 8 else unset) = period := by
    by_cases status : expected.1 = 0
    · rw [if_pos status]
      exact visiblePeriod status
    · rw [if_neg status]
      have noValue : expected.1 ≠ 0 → expected.2 = none := by
        unfold expected Quic.PTOPeriod.period
        dsimp only
        split
        · intro fail
          exact (fail rfl).elim
        · intro _
          rfl
      unfold period
      rw [noValue status]
      rfl
  obtain ⟨value, valueRun, valuePC, valueWord, valueSP, valueConn, valueIndex, valuePrevious, valueSpace, valueMem⟩ :=
    period_value_equal mapping base sp conn expected.1 valueStatus s fallback valueMode atPC atStatus
      atSP atConn valueGrants.1 valueGrants.2.1 valueGrants.2.2.1 valueGrants.2.2.2
  have resume : value.regs.get? .PC = some (atOffset base (originSite fallback)) := by
    cases fallback <;> exact valuePC
  let grant := originGrants value valueRun
  have boundSpace := valueSpace.trans atSpace
  have boundPeriod := valueWord.trans (congrArg some returnedWord)
  obtain ⟨originRun, originPC, originWord, originPeriod, originSP, originConn, originIndex, originPrevious,
      originSpace, originMem⟩ :=
    origin_equal mapping base sp space clock period value fallback clockStatus originStatus clockMode originMode
      resume valueSP boundSpace boundPeriod grant.1 grant.2.1 grant.2.2
  let combined := valueRun.append originRun
  let addGrant := deadlineGrants _ combined
  obtain ⟨t, arithmetic, finalPC, finalValue, finalSP, finalConn, finalIndex, finalPrevious,
      finalSpace, finalMem⟩ :=
    deadline_equal mapping base origin period _ fallback originPC
      (originWord.trans (congrArg some visibleOrigin)) originPeriod addGrant.1 addGrant.2.1
      addGrant.2.2.1 addGrant.2.2.2.1 addGrant.2.2.2.2.1 addGrant.2.2.2.2.2
  refine ⟨t, combined.append arithmetic, finalPC, ?_, finalSP.trans originSP,
    finalConn.trans (originConn.trans valueConn), finalIndex.trans (originIndex.trans valueIndex),
    finalPrevious.trans (originPrevious.trans valuePrevious), finalSpace.trans originSpace,
    finalMem.trans (originMem.trans valueMem)⟩
  rw [deadline_period]
  exact finalValue

end Quic.SetLossTimer.RISCV64
