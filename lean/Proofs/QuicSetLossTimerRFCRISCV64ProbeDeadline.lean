import Expected.QuicSetLossTimerRFCRISCV64ProbeDeadline
import Proofs.QuicSetLossTimerRFCRISCV64PeriodValue
import Proofs.QuicSetLossTimerRFCRISCV64Origin
import Proofs.QuicSetLossTimerRFCRISCV64Deadline
import Proofs.QuicSetLossTimerRFCRISCV64CommitBlock

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

private theorem deadline_period_uncapped (r : Recovery) (space : Space) (origin : Word) :
    probeDeadline r space origin = deadline origin
      ((Quic.PTOPeriodUncapped.period space.id r.smooth r.variance r.delay r.backoff).2.getD unset).toNat := by
  have valid : space.id.toNat ≤ 2 := by cases space <;> decide
  have dur : duration r space = Quic.PTOPeriodUncapped.duration space.id r.smooth
      r.variance r.delay r.backoff := by cases space <;> rfl
  unfold probeDeadline Quic.PTOPeriodUncapped.period
  rw [← dur]
  simp only [valid, true_and]
  split
  · rename_i fits
    simp only [Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  · rename_i over
    have lm : latest.toNat = 18446744073709551614 := by decide
    have um : unset.toNat = 18446744073709551615 := by decide
    unfold deadline
    rw [Option.getD_none, lm, um, Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]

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
        unfold expected Quic.PTOPeriodUncapped.period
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
  rw [deadline_period_uncapped]
  exact finalValue

end Quic.SetLossTimer.RFC9002.RISCV64
