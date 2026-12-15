import Expected.QuicSetLossTimerRFCRISCV64ProbeScanPointer
import Expected.QuicSetLossTimerRFCRISCV64ProbeScan
import Proofs.QuicSetLossTimerRFCRISCV64ProbeIteration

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

theorem probe_scan_equal : ProbeScanExpected := by
  intro base sp conn clock r s first minimum atPC atSP atConn atIndex atPrevious start next last
  obtain ⟨u, firstRun⟩ :=
    probe_iteration_equal base sp conn clock unset s r .initial atPC atSP atConn atIndex atPrevious start
  obtain ⟨secondEntry⟩ := next u firstRun
  have firstFacts := firstRun
  obtain ⟨_, _, _, _, _, _, _, _, _, uPC, uIndex, uMinimum, uSP, uConn⟩ := firstFacts
  rw [foldUnset] at uMinimum
  obtain ⟨v, secondRun⟩ :=
    probe_iteration_equal base sp conn clock first u r .handshake uPC uSP uConn uIndex uMinimum secondEntry
  obtain ⟨thirdEntry⟩ := last u v secondEntry firstRun secondRun
  have secondFacts := secondRun
  obtain ⟨_, _, _, _, _, _, _, _, _, vPC, vIndex, vMinimum, vSP, vConn⟩ := secondFacts
  obtain ⟨t, thirdRun⟩ :=
    probe_iteration_equal base sp conn clock minimum v r .application vPC vSP vConn vIndex vMinimum thirdEntry
  have thirdFacts := thirdRun
  obtain ⟨_, _, _, _, _, _, _, _, _, finalPC, finalIndex, finalMinimum, finalSP, finalConn⟩ := thirdFacts
  exact ⟨u, v, t, secondEntry, thirdEntry, firstRun, secondRun, thirdRun,
    finalPC, finalMinimum, finalIndex, finalSP, finalConn⟩

theorem probe_scan_pointer_equal : ProbeScanPointerExpected := by
  intro base sp conn clock r s first minimum atPC atSP atConn atIndex atPrevious start next last
  obtain ⟨u, firstRun⟩ :=
    probe_iteration_equal base sp conn clock unset s r .initial atPC atSP atConn atIndex atPrevious start
  obtain ⟨secondEntry⟩ := next u firstRun
  have firstFacts := firstRun
  obtain ⟨_, _, _, _, _, _, _, _, _, uPC, uIndex, uMinimum, uSP, uConn⟩ := firstFacts
  rw [foldUnset] at uMinimum
  obtain ⟨v, secondRun⟩ :=
    probe_iteration_equal base sp conn clock first u r .handshake uPC uSP uConn uIndex uMinimum secondEntry
  obtain ⟨thirdEntry⟩ := last u v secondEntry firstRun secondRun
  have secondFacts := secondRun
  obtain ⟨_, _, _, _, _, _, _, _, _, vPC, vIndex, vMinimum, vSP, vConn⟩ := secondFacts
  obtain ⟨t, thirdRun, appPointer⟩ :=
    probe_pointer_equal base sp conn clock minimum v r .application vPC vSP vConn vIndex vMinimum thirdEntry
  have thirdFacts := thirdRun
  obtain ⟨_, _, _, _, _, _, _, _, _, finalPC, finalIndex, finalMinimum, finalSP, finalConn⟩ := thirdFacts
  exact ⟨u, v, t, secondEntry, thirdEntry, firstRun, secondRun, thirdRun,
    finalPC, finalMinimum, finalIndex, finalSP, finalConn, appPointer⟩

end Quic.SetLossTimer.RFC9002.RISCV64
