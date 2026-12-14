import Expected.QuicSetLossTimerRFCRISCV64Execution
import Proofs.QuicSetLossTimerRFCRISCV64Entry
import Proofs.QuicSetLossTimerRFCRISCV64Dispatch
import Proofs.QuicSetLossTimerRFCRISCV64Epilogue

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

theorem timer_execution_equal : TimerExecutionExpected := by
  intro base stack conn clock i s atPC atSP atConn atClock entry
  let sp := stack - 64
  let preparation := entry.prologue
  have setup := preparation.setup
  obtain ⟨entryRun, dispatchPC, dispatchSP, dispatchConn, dispatchIndex, dispatchMinimum, _⟩ :=
    entry_equal preparation.mapping base stack conn clock preparation.clockPhysical s preparation.values
      preparation.physical atPC atSP atConn atClock preparation.allocate preparation.spill setup.1 setup.2.1
      setup.2.2.1 setup.2.2.2.1 setup.2.2.2.2.1 setup.2.2.2.2.2
  obtain ⟨access⟩ := entry.body _ entryRun
  obtain ⟨ready, bodyRun⟩ :=
    dispatch_equal base sp conn clock i _ dispatchPC dispatchSP dispatchConn dispatchIndex dispatchMinimum access
  obtain ⟨exitAccess, originalFrame⟩ := entry.finish _ ready access entryRun bodyRun
  have bodyFacts := bodyRun
  obtain ⟨_, _, _, _, _, _, commitPC, commitDeadline, commitSP, commitConn⟩ := bodyFacts
  obtain ⟨aligned, compressed, compressedAddress, compressedWritten, noLanding, noLandingAddress,
    fetchAddress, fetchStore, fetchStatus, ordinaryWrite, alignedStore, alignedRelease,
    alignedReturn, alignedTarget, compressedLoaded, compressedReleased, compressedStaged,
    noLandingReturn, fetchRelease, fetchReturn⟩ := exitAccess.cache
  obtain ⟨t, epilogue, _, finalPC, finalRA, finalSP, finalIndex, finalMinimum, finalSpace, finalConn,
      finalStatus, finalMem⟩ :=
    epilogue_equal exitAccess.mapping base conn sp (choose i) exitAccess.physical ready
      commitPC commitConn commitDeadline commitSP aligned compressed compressedAddress compressedWritten
      noLanding noLandingAddress fetchAddress fetchStore fetchStatus ordinaryWrite alignedStore exitAccess.restores
      alignedRelease alignedReturn alignedTarget compressedLoaded compressedReleased compressedStaged
      noLandingReturn fetchRelease fetchReturn
  have restoredSP : sp + 64 = stack := by simp [sp, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  refine ⟨_, ready, t, access, exitAccess, entryRun, bodyRun, epilogue,
    finalPC.trans originalFrame.1.symm, finalRA.trans originalFrame.1.symm, ?_, finalStatus,
    finalIndex.trans originalFrame.2.1.symm, finalMinimum.trans originalFrame.2.2.1.symm,
    finalSpace.trans originalFrame.2.2.2.1.symm, finalConn.trans originalFrame.2.2.2.2.symm, finalMem⟩
  simpa only [restoredSP] using finalSP

end Quic.SetLossTimer.RFC9002.RISCV64
