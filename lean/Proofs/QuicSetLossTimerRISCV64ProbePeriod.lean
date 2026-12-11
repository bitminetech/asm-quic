import Expected.QuicSetLossTimerRISCV64ProbePeriod
import Proofs.QuicSetLossTimerRISCV64PeriodRun
import Proofs.QuicSetLossTimerRISCV64ProbeDeadline

noncomputable section

namespace Quic.SetLossTimer.RISCV64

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
  obtain ⟨t, deadlineRun, finalPC, deadlineWord, finalSP, finalConn, finalIndex, finalMinimum, finalSpace, finalMem⟩ :=
    probe_deadline_equal entry.after base sp conn space clock (ptoOrigin fallback r kind) returned fallback r kind
      entry.valueStatus entry.clockStatus entry.originStatus entry.valueMode entry.clockMode entry.originMode
      (by cases fallback <;> exact returnedPC) stopped returnedSP returnedConn (returnedSpace.trans atSpace)
      entry.periodVisible entry.originVisible (entry.valueGrants returned calleeRun)
      (entry.originGrants returned · calleeRun ·) (entry.deadlineGrants returned · calleeRun ·)
  exact ⟨t, returned, setup, calleeRun, count, deadlineRun, finalPC, deadlineWord, finalSP, finalConn,
    finalIndex.trans returnedIndex, finalMinimum.trans returnedMinimum, finalSpace, finalMem.trans returnedMem⟩

end Quic.SetLossTimer.RISCV64
