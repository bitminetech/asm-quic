import Expected.QuicSetLossTimerRFCRISCV64Dispatch
import Proofs.QuicSetLossTimerRFCRISCV64LossScan
import Proofs.QuicSetLossTimerRFCRISCV64LossGate
import Proofs.QuicSetLossTimerRFCRISCV64ProbeScan
import Proofs.QuicSetLossTimerRFCRISCV64AntiDispatch

import Proofs.QuicSetLossTimerRFCRISCV64Amplification
import Proofs.QuicSetLossTimerRFCSelection

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

theorem dispatch_equal : DispatchExpected := by
  intro base sp conn clock i s atPC atSP atConn atIndex atPrevious entry
  let r := i.recovery
  obtain ⟨u, v, scanned, second, third, firstRun, secondRun, thirdRun,
    scannedPC, scannedMinimum, _, scannedSP, scannedConn⟩ :=
    loss_scan_equal base sp conn r s atPC atSP atConn atIndex atPrevious entry.scan.start
      entry.scan.second entry.scan.third
  have scannedRun : LossScanFetched base sp conn r s scanned entry.scan :=
    ⟨u, v, second, third, firstRun, secondRun, thirdRun⟩
  obtain ⟨gate⟩ := entry.gate scanned scannedRun
  obtain ⟨gated, rawGate, gatePC, gateSP, gateConn, gateMinimum, gateMem⟩ :=
    loss_gate_equal gate.mapping base sp conn (lossMinimum r) scanned gate.status gate.mode
      scannedPC scannedSP scannedConn scannedMinimum gate.sentinel gate.lossTest
      gate.rest.1 gate.rest.2.1 gate.rest.2.2
  have gateRun := rawGate
  rw [gate.stateVisible] at gateRun
  have dispatchedPC : gated.regs.get? .PC = some (atOffset base (if stopsAtLoss r then 324 else 70)) := by
    simpa only [gate.stateVisible, stopsAtLoss] using gatePC
  by_cases stop : stopsAtLoss r
  · have pc : gated.regs.get? .PC = some (atOffset base 324) := by
      simpa only [if_pos stop] using dispatchedPC
    refine ⟨gated, scanned, gated, scannedRun, gateRun, gateMem, Or.inl ⟨stop, rfl⟩, pc, ?_, gateSP, gateConn⟩
    have chosen : choose i = lossMinimum r := if_pos stop
    exact gateMinimum.trans (congrArg some chosen.symm)
  · have pc : gated.regs.get? .PC = some (atOffset base 70) := by
      simpa only [if_neg stop] using dispatchedPC
    have noLoss : lossMinimum r = unset := Classical.byContradiction (fun h => stop (Or.inl h))
    obtain ⟨credit⟩ := entry.credit scanned gated stop scannedRun gateRun
    obtain ⟨checked, checkedRun, checkedPC, checkedSP, checkedConn, _, checkedDeadline, _, checkedMem⟩ :=
      amplification_equal base conn i gated pc gateConn credit
    by_cases blocked : amplificationBlocked i
    · have finishPC : checked.regs.get? .PC = some (atOffset base 324) := by
        simpa only [if_pos blocked] using checkedPC
      have chosen : choose i = unset := by
        rw [← scanSelection_equal i]
        exact (if_neg stop).trans (if_pos blocked)
      refine ⟨checked, scanned, gated, scannedRun, gateRun, gateMem,
        Or.inr ⟨stop, checked, checkedRun, checkedMem, Or.inl ⟨blocked, rfl⟩⟩, finishPC, ?_,
        checkedSP.trans gateSP, checkedConn⟩
      exact checkedDeadline.trans (gateMinimum.trans (congrArg some (noLoss.trans chosen.symm)))
    · have resetPC : checked.regs.get? .PC = some (atOffset base 136) := by
        simpa only [if_neg blocked] using checkedPC
      obtain ⟨mapping, grant⟩ := entry.reset scanned gated checked stop blocked scannedRun gateRun checkedRun
      have step := scalar_equal mapping base 0 0 checked 7 resetPC
      simp only [scalarSite, BitVec.add_assoc] at step
      obtain ⟨initialized, resetRun, resetEffect⟩ := step rfl rfl grant.aligned grant.compressed grant.fetched
      have effective : initialized = registerAt checked base 138 .x18 0 := resetEffect
      rw [effective] at resetRun
      let start := registerAt checked base 138 .x18 0
      have startSP : start.regs.get? .x2 = some sp := by
        simp (disch := decide) only [start, registerAt, stageAt, setPC, read_put_other, checkedSP, gateSP]
      have startConn : start.regs.get? .x9 = some conn := by
        simp (disch := decide) only [start, registerAt, stageAt, setPC, read_put_other, checkedConn]
      have startIndex : start.regs.get? .x18 = some 0 := by
        simp (disch := decide) only [start, registerAt, stageAt, setPC, read_put_other, read_put]
      have startMinimum : start.regs.get? .x19 = some unset := by
        simp (disch := decide) only [start, registerAt, stageAt, setPC, read_put_other, checkedDeadline, gateMinimum, noLoss]
      obtain ⟨probe⟩ := entry.probe scanned gated checked start stop blocked scannedRun gateRun checkedRun resetRun
      obtain ⟨p0, p1, probed, pSecond, pThird, pFirstRun, pSecondRun, pThirdRun,
        probePC, probeMinimumWord, probeIndex, probeSP, probeConn, appPointer⟩ :=
        probe_scan_pointer_equal base sp conn clock r start (read_put _ _ _) startSP startConn startIndex
          startMinimum probe.start probe.second probe.third
      have probeRun : ProbeScanFetched base sp conn clock r start probed probe :=
        ⟨p0, p1, pSecond, pThird, pFirstRun, pSecondRun, pThirdRun⟩
      obtain ⟨anti⟩ := entry.anti scanned gated checked start probed probe stop blocked scannedRun gateRun checkedRun resetRun probeRun
      obtain ⟨t, antiRun⟩ := anti_dispatch_equal base sp conn clock _ (probeMinimum r) probed i
        probePC probeSP probeConn probeIndex probeMinimumWord appPointer anti
      have facts := antiRun
      obtain ⟨_, _, _, _, finalPC, finalMinimum, finalSP, finalConn⟩ := facts
      have fallback : needsFallback i (probeMinimum r) ↔
          probeMinimum r = unset ∧ (r.space .application).inFlight = 0 ∧ ¬peerCompletedValidation i := by
        unfold needsFallback peerCompletedValidation
        cases h : r.confirmed
        · constructor
          · intro e
            exact ⟨e.1, e.2.1, fun h => h.elim (fun x => x e.2.2.1)
              (fun x => x.elim (fun a => a e.2.2.2.2) (fun b => by rw [e.2.2.2.1] at b; cases b))⟩
          · intro e
            exact ⟨e.1, e.2.1, Classical.byContradiction (fun x => e.2.2 (.inl x)),
              rfl, Classical.byContradiction (fun x => e.2.2 (.inr (.inl x)))⟩
        · constructor
          · intro e
            cases e.2.2.2.1
          · intro e
            exact (e.2.2 (.inr (.inr rfl))).elim
      have chosen : choose i = postProbeDeadline i (probeMinimum r) := by
        rw [← scanSelection_equal i]
        unfold scanSelection postProbeDeadline
        rw [if_neg stop, if_neg blocked]
        simp only [fallback]
        rfl
      refine ⟨t, scanned, gated, scannedRun, gateRun, gateMem, Or.inr
        ⟨stop, checked, checkedRun, checkedMem, Or.inr
          ⟨blocked, start, probed, probe, resetRun, rfl, probeRun, antiRun⟩⟩, finalPC, ?_, finalSP, finalConn⟩
      exact finalMinimum.trans (congrArg some chosen.symm)

end Quic.SetLossTimer.RFC9002.RISCV64
