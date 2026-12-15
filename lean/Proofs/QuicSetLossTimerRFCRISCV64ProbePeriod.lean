import Proofs.QuicSetLossTimerRFCRISCV64LookupRun
import Expected.QuicSetLossTimerRFCRISCV64ProbePeriod
import Proofs.QuicSetLossTimerRFCRISCV64PeriodRun
import Proofs.QuicSetLossTimerRFCRISCV64ProbeDeadline

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64

open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

theorem PeriodComputationEntry.inputs (p : PeriodComputationEntry base sp conn index space clock s fallback r kind) :
    Quic.PTOPeriodUncapped.RISCV64.inputs p.leaf.toContext =
      ⟨kind.id, r.smooth, r.variance, r.delay, r.backoff⟩ := by
  have input : p.leaf.p.spacePtr = sp + 48 := by
    apply Option.some.inj
    rw [← p.leaf.space, p.entered]
    simp (disch := decide) only [afterCall, periodPrepared, periodInput, registerAt, setPC,
      stageAt, read_put_other, read_put]
  have slot : mappedBytes p.leaf.map (sp + 48) 8 = periodSpace fallback index := by
    apply p.inputMap.word (s := stageAt (periodIndex base fallback s conn index) base (periodSetupStart fallback + 6))
    rw [p.entered]
    rfl
  have first : (Quic.PTOPeriodUncapped.RISCV64.inputs p.leaf.toContext).space = kind.id := by
    change mappedBytes p.leaf.map p.leaf.p.spacePtr 8 = _
    rw [input,slot,p.selected]
  obtain ⟨a,b,c,d⟩ := p.stableConnection
  rw [← first,← a,← b,← c,← d]

theorem probe_period_equal : ProbePeriodExpected := by
  intro base sp conn index space clock s fallback r kind atPC atSP atConn atIndex atSpace entry
  have leafInputs := entry.inputs
  rw [← entry.selected] at leafInputs
  obtain ⟨returned, setup, calleeRun, count, _, _, _, returnedPC, stopped, returnedSP, returnedConn,
    returnedIndex, returnedMinimum, returnedSpace, returnedMem⟩ :=
    period_run_equal entry.before base sp conn index entry.physical s fallback r entry.leaf entry.output
      atPC atSP atConn atIndex entry.move entry.select entry.save entry.input entry.outputPointer entry.write
      entry.aligned entry.call entry.callee entry.returnPC entry.entered leafInputs
  rw [entry.selected] at stopped returnedMem
  have visible :
      let result := Quic.PTOPeriodUncapped.period kind.id r.smooth r.variance r.delay r.backoff
      result.1 = 0 → mappedBytes entry.after (sp + 56) 8 = result.2.getD unset := by
    intro result ok
    have map := entry.resultMap returned calleeRun.1 (stopped.trans (congrArg some ok))
    unfold result Quic.PTOPeriodUncapped.period at ok ⊢
    unfold Quic.PTOPeriodUncapped.period at returnedMem
    dsimp only at ok returnedMem ⊢
    split at ok
    · rename_i success
      rw [if_pos success] at returnedMem ⊢
      exact map.word (s := patchWord s entry.physical kind.id) returnedMem
    · contradiction
  obtain ⟨t, deadlineRun, finalPC, deadlineWord, finalSP, finalConn, finalIndex, finalMinimum, finalSpace, finalMem⟩ :=
    probe_deadline_equal entry.after base sp conn space clock (ptoOrigin fallback r kind) returned fallback r kind
      entry.valueStatus entry.clockStatus entry.originStatus entry.valueMode entry.clockMode entry.originMode
      (by cases fallback <;> exact returnedPC) stopped returnedSP returnedConn (returnedSpace.trans atSpace)
      visible entry.originVisible (entry.valueGrants returned calleeRun.1)
      (entry.originGrants returned · calleeRun.1 ·) (entry.deadlineGrants returned · calleeRun.1 ·)
  exact ⟨t, returned, setup, calleeRun, count, deadlineRun, finalPC, deadlineWord, finalSP, finalConn,
    finalIndex.trans returnedIndex, finalMinimum.trans returnedMinimum, finalSpace, finalMem.trans returnedMem⟩

end Quic.SetLossTimer.RFC9002.RISCV64
