import Expected.QuicSetLossTimerRFCRISCV64ProbePointer
import Expected.QuicSetLossTimerRFCRISCV64ProbeIteration
import Proofs.QuicSetLossTimerRFCRISCV64LookupRun
import Proofs.QuicSetLossTimerRFCRISCV64ProbeRead
import Proofs.QuicSetLossTimerRFCRISCV64ProbeGate
import Proofs.QuicSetLossTimerRFCRISCV64ProbePeriod
import Proofs.QuicSetLossTimerRFCRISCV64ProbeAdvance

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

theorem confirmation_mask (flags : Word) : (flags &&& 8#64) = 0#64 ↔ flags.getLsbD 3 = false := by
  have mask (i : Nat) (h : i < 64) : (8#64).getLsbD i = decide (3 = i) := by
    rw [BitVec.getLsbD_ofNat]
    change (decide (i < 64) && (2^3 : Nat).testBit i) = _
    rw [Nat.testBit_two_pow]
    simp [h]
  constructor
  · intro clear
    have bit := congrArg (fun v : Word => v.getLsbD 3) clear
    simpa using bit
  · intro clear
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, mask i hi]
    by_cases h : 3 = i
    · subst i
      simpa using clear
    · simp [h]

private theorem earlierUnsetLeft (previous : Word) : earlier unset previous = previous := by
  have bound := previous.isLt
  have max : unset.toNat = 2^64-1 := by decide
  have notEarlier : ¬unset.toNat < previous.toNat := by omega
  exact if_neg notEarlier

theorem probe_pointer_equal : ProbePointerExpected := by
  intro base sp conn clock previous s r kind atPC atSP atConn atIndex atPrevious entry
  have valid : Quic.Space.Registered.validIndex kind.id := by
    unfold Quic.Space.Registered.validIndex
    cases kind <;> decide
  let physical := entry.scratch
  let address := Quic.Space.Registered.result kind.id + conn
  let flight := (r.space kind).inFlight
  obtain ⟨returned, call, leaf, returnedPC, _, returnedSP, restoredConn, returnedIndex,
    restoredMinimum, returnedMem⟩ :=
    lookup_run_equal entry.before base sp physical kind.id s true entry.load entry.leaf atPC atSP atIndex
      entry.move entry.spill entry.input entry.output entry.scratchRAM entry.aligned entry.callGrant
      entry.entry entry.call entry.leafAt
      (lookupAdmission true valid entry.entry entry.call entry.leafAt entry.platform (lookupWord entry.leafAt entry.inputMap))
      (lookupWord entry.leafAt entry.inputMap)
  have returnedConn := restoredConn.trans atConn
  have readGrant := entry.reads returned leaf.1
  obtain ⟨readRun, readPC, readFlight, readSpace, readSP, readConn, readIndex, readPrevious, readMem⟩ :=
    probe_read_equal entry.after base sp conn kind.id returned.machine entry.scratchStatus entry.flightStatus
      entry.scratchMode entry.flightMode returnedPC returnedSP returnedConn (readGrant.1.word returnedMem) readGrant.2.1
      readGrant.2.2.1 readGrant.2.2.2.1 readGrant.2.2.2.2
  have actualFlight := readFlight.trans (congrArg some entry.flightVisible)
  have gateGrant := entry.gate returned _ leaf.1 readRun
  obtain ⟨gated, gateRun, gatePC, gateSP, gateConn, gateIndex, gatePrevious, gateSpace, gateMem⟩ :=
    probe_gate_equal entry.after base sp conn kind.id flight _ entry.flagsStatus entry.flagsMode
      readPC actualFlight (readIndex.trans returnedIndex) readSP readConn gateGrant.1 gateGrant.2.1
      gateGrant.2.2.1 gateGrant.2.2.2.1 gateGrant.2.2.2.2.1 gateGrant.2.2.2.2.2
  have application : kind.id = (2 : Word) ↔ kind = .application := by cases kind <;> decide
  have clearIff : r.flags &&& (8 : Word) = (0 : Word) ↔ r.flags.getLsbD 3 = false := confirmation_mask r.flags
  have eligiblePC : gated.regs.get? .PC = some (atOffset base (if probeSkipped r kind then 228 else 182)) := by
    simpa only [probeSkipped, Recovery.confirmed, entry.flagsVisible, application, clearIff] using gatePC
  have gateMemory := gateMem.trans (readMem.trans returnedMem)
  have prior := gatePrevious.trans (readPrevious.trans (restoredMinimum.trans atPrevious))
  by_cases skipped : probeSkipped r kind
  · have pc : gated.regs.get? .PC = some (atOffset base 228) := by rwa [if_pos skipped] at eligiblePC
    have allowance := entry.inactiveAdvance returned _ gated skipped leaf.1 readRun gateRun
    obtain ⟨t, advance, finalPC, finalIndex, finalSP, finalConn, finalMinimum, finalSpace, finalMem⟩ :=
      probe_advance_equal entry.after base kind.id gated pc gateIndex allowance.1 allowance.2.1 allowance.2.2
    have contribution : flightDeadline r kind = unset := if_pos skipped
    have minimum : t.regs.get? .x19 = some (earlier (flightDeadline r kind) previous) := by
      rw [contribution, earlierUnsetLeft]
      exact finalMinimum.trans prior
    refine ⟨t, ⟨returned, _, gated, call, leaf, readRun, gateRun, gateMemory,
      Or.inl ⟨skipped, advance, finalMem⟩, finalPC, finalIndex, minimum,
      finalSP.trans gateSP, finalConn.trans gateConn⟩, ?_⟩
    exact finalSpace.trans (gateSpace.trans readSpace)
  · have pc : gated.regs.get? .PC = some (atOffset base 182) := by rwa [if_neg skipped] at eligiblePC
    obtain ⟨computation⟩ := entry.periodEntry returned _ gated skipped leaf.1 readRun gateRun
    obtain ⟨computed, computedRun⟩ :=
      probe_period_equal base sp conn kind.id address clock gated false r kind pc gateSP gateConn gateIndex
        (gateSpace.trans readSpace) computation
    have computedFacts := computedRun
    obtain ⟨_, _, _, _, _, computedPC, candidate, computedSP, computedConn, computedIndex,
      computedPrevious, computedSpace, _⟩ := computedFacts
    have updateGrant := entry.update returned _ gated computed computation skipped leaf.1 readRun gateRun computedRun
    obtain ⟨updated, updatedRun, updatedPC, minimum, updatedSP, updatedConn, updatedIndex, updatedSpace, updatedMem⟩ :=
      probe_update_equal entry.after base (probeDeadline r kind (r.space kind).lastSent) previous computed
        computedPC candidate (computedPrevious.trans prior) updateGrant.1 updateGrant.2
    have allowance := entry.activeAdvance returned _ gated computed computation skipped leaf.1 readRun gateRun computedRun updated updatedRun
    obtain ⟨t, advance, finalPC, finalIndex, finalSP, finalConn, finalMinimum, finalSpace, finalMem⟩ :=
      probe_advance_equal entry.after base kind.id updated updatedPC (updatedIndex.trans computedIndex)
        allowance.1 allowance.2.1 allowance.2.2
    have contribution : flightDeadline r kind = probeDeadline r kind (r.space kind).lastSent := if_neg skipped
    have minimumResult : t.regs.get? .x19 = some (earlier (flightDeadline r kind) previous) := by
      rw [contribution]
      exact finalMinimum.trans minimum
    refine ⟨t, ⟨returned, _, gated, call, leaf, readRun, gateRun, gateMemory,
      Or.inr ⟨skipped, computed, updated, computation, computedRun, updatedRun, advance, finalMem.trans updatedMem⟩,
      finalPC, finalIndex, minimumResult, finalSP.trans (updatedSP.trans computedSP),
      finalConn.trans (updatedConn.trans computedConn)⟩, ?_⟩
    exact finalSpace.trans (updatedSpace.trans computedSpace)

theorem probe_iteration_equal : ProbeIterationExpected := by
  intro base sp conn clock previous s r kind pc spReg connReg indexReg prevReg entry
  obtain ⟨t, run, _⟩ := probe_pointer_equal base sp conn clock previous s r kind pc spReg connReg indexReg prevReg entry
  exact ⟨t, run⟩

end Quic.SetLossTimer.RFC9002.RISCV64
