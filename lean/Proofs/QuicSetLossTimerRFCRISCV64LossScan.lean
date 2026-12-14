import Expected.QuicSetLossTimerRFCRISCV64LossScan
import Proofs.QuicSetLossTimerRFCRISCV64LossIteration

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.PTOPeriod (Word)

private theorem foldUnset (w : Word) : earlier w unset = w := by
  unfold earlier
  have bound := w.isLt
  have max : unset.toNat = 2^64-1 := by decide
  by_cases h : w.toNat < unset.toNat
  · exact if_pos h
  · rw [if_neg h]
    apply BitVec.eq_of_toNat_eq
    omega

private theorem runIteration (base sp conn index previous candidate : Word) (s : RAMMachine)
    (valid : Quic.Space.Registered.validIndex index)
    (atPC : s.regs.get? .PC = some (atOffset base 20))
    (atSP : s.regs.get? .x2 = some sp) (atConn : s.regs.get? .x9 = some conn)
    (atIndex : s.regs.get? .x18 = some index) (atPrevious : s.regs.get? .x19 = some previous)
    (entry : LossIterationEntry base sp conn index previous candidate s) :
    ∃ t, LossIterationFetched base sp conn index previous candidate s t entry := by
  obtain ⟨returned, t, setup, leaf, resumed, finalPC, finalMinimum, finalIndex, finalSP, finalConn, finalMem⟩ :=
    loss_iteration_equal entry.before entry.after base sp entry.scratch conn index previous s entry.load
      entry.leaf entry.scratchStatus entry.deadlineStatus entry.scratchMode entry.deadlineMode
      atPC atSP atConn atIndex atPrevious entry.move entry.spill entry.input entry.output entry.scratchRAM
      entry.aligned entry.callGrant entry.entry entry.call entry.leafAt
      (lookupAdmission false valid entry.entry entry.call entry.leafAt entry.platform (lookupWord entry.leafAt entry.inputMap))
      (lookupWord entry.leafAt entry.inputMap)
      entry.continuation
  rw [entry.candidateVisible] at resumed finalMinimum
  exact ⟨t, returned, setup, leaf, resumed, finalPC, finalMinimum, finalIndex, finalSP, finalConn, finalMem⟩

theorem loss_scan_equal : LossScanExpected := by
  intro base sp conn recovery s first second third minimum atPC atSP atConn atIndex atPrevious start next last
  obtain ⟨u, firstRun⟩ := runIteration base sp conn 0 unset first s (by unfold Quic.Space.Registered.validIndex; decide) atPC atSP atConn atIndex atPrevious start
  obtain ⟨secondEntry⟩ := next u firstRun
  have firstFacts := firstRun
  obtain ⟨_, _, _, _, uPC, uMinimum, uIndex, uSP, uConn, _⟩ := firstFacts
  rw [foldUnset] at uMinimum
  obtain ⟨v, secondRun⟩ :=
    runIteration base sp conn 1 first second u (by unfold Quic.Space.Registered.validIndex; decide) uPC uSP uConn uIndex uMinimum secondEntry
  obtain ⟨thirdEntry⟩ := last u v secondEntry firstRun secondRun
  have secondFacts := secondRun
  obtain ⟨_, _, _, _, vPC, vMinimum, vIndex, vSP, vConn, _⟩ := secondFacts
  obtain ⟨t, thirdRun⟩ :=
    runIteration base sp conn 2 minimum third v (by unfold Quic.Space.Registered.validIndex; decide) vPC vSP vConn vIndex vMinimum thirdEntry
  have thirdFacts := thirdRun
  obtain ⟨_, _, _, _, finalPC, finalMinimum, finalIndex, finalSP, finalConn, _⟩ := thirdFacts
  exact ⟨u, v, t, secondEntry, thirdEntry, firstRun, secondRun, thirdRun,
    finalPC, finalMinimum, finalIndex, finalSP, finalConn⟩

end Quic.SetLossTimer.RFC9002.RISCV64
