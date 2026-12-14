import Expected.QuicSetLossTimerRFCRISCV64LossIteration
import Proofs.QuicSetLossTimerRFCRISCV64LookupRun
import Proofs.QuicSetLossTimerRFCRISCV64LossContinue

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

theorem loss_iteration_equal : LossIterationExpected := by
  intro mapping followingMapping base sp scratchPhys conn index previous s load leaf
    scratchStatus deadlineStatus scratchMode deadlineMode moved stored input prepared address candidate
    atPC atSP atConn atIndex atPrevious moveGrant spillGrant inputGrant outputGrant scratchRAM
    scratchAlignment callGrant entry call leafAt leafEntry scratchVisible next
  obtain ⟨returned, prep, fetchedLeaf, returnedPC, _, returnedSP, returnedConn, returnedIndex,
      returnedPrevious, returnedMem⟩ :=
    lookup_run_equal mapping base sp scratchPhys index s false load leaf atPC atSP atIndex
      moveGrant spillGrant inputGrant outputGrant scratchRAM scratchAlignment callGrant entry call
      leafAt leafEntry scratchVisible
  have grant := next returned fetchedLeaf.1
  obtain ⟨t, resumed, finalPC, finalMinimum, finalIndex, finalSP, finalConn, finalMem⟩ :=
    loss_continue_equal followingMapping base sp conn index previous returned.machine scratchStatus
      deadlineStatus scratchMode deadlineMode returnedPC returnedSP (returnedConn.trans atConn)
      returnedIndex (returnedPrevious.trans atPrevious) (grant.scratchMap.word returnedMem) grant.scratchRead
      grant.addressAdd grant.deadlineRead grant.select
  exact ⟨returned, t, prep, fetchedLeaf, resumed, finalPC, finalMinimum, finalIndex, finalSP,
    finalConn, finalMem.trans returnedMem⟩

end Quic.SetLossTimer.RFC9002.RISCV64
