import Expected.QuicSetLossTimerRFCRISCV64LossContinue
import Proofs.QuicSetLossTimerRFCRISCV64LookupRead
import Proofs.QuicSetLossTimerRFCRISCV64LossSelect
import Proofs.QuicSetLossTimerRFCRISCV64CommitBlock

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

theorem loss_continue_equal : LossContinueExpected := by
  intro mapping base sp conn index previous s scratchStatus deadlineStatus scratchMode deadlineMode
    offset readResult addressed address candidate loaded atPC atSP atConn atIndex atPrevious
    scratch scratchGrant addGrant deadlineGrant selectGrant
  obtain ⟨readTrace, loadedPC, loadedValue, loadedSP, loadedConn, loadedIndex, loadedPrevious, loadedMem⟩ :=
    lookup_read_equal mapping base sp conn index s scratchStatus deadlineStatus scratchMode
      deadlineMode atPC atSP atConn scratch scratchGrant addGrant deadlineGrant
  obtain ⟨t, selectTrace, finalPC, finalMinimum, finalIndex, finalSP, finalConn, finalMem⟩ :=
    loss_select_equal mapping base index candidate previous loaded loadedPC (loadedPrevious.trans atPrevious)
      (loadedIndex.trans atIndex) loadedValue selectGrant.compare selectGrant.update selectGrant.increment
      selectGrant.limit selectGrant.backEdge
  exact ⟨t, readTrace.append selectTrace, finalPC, finalMinimum, finalIndex,
    finalSP.trans loadedSP, finalConn.trans loadedConn, finalMem.trans loadedMem⟩

end Quic.SetLossTimer.RFC9002.RISCV64
