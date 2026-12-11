import Expected.QuicSetLossTimerRISCV64Dispatch
import Proofs.QuicSetLossTimerRISCV64LossScan
import Proofs.QuicSetLossTimerRISCV64LossGate
import Proofs.QuicSetLossTimerRISCV64ProbeScan
import Proofs.QuicSetLossTimerRISCV64AntiDispatch

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

theorem dispatch_equal : DispatchExpected := by
  intro base sp conn clock r s atPC atSP atConn atIndex atPrevious entry
  obtain ⟨u, v, scanned, second, third, firstRun, secondRun, thirdRun,
    scannedPC, scannedMinimum, _, scannedSP, scannedConn⟩ :=
    loss_scan_equal base sp conn r s atPC atSP atConn atIndex atPrevious entry.scan.start
      entry.scan.second entry.scan.third
  have scannedRun : LossScanFetched base sp conn r s scanned entry.scan :=
    ⟨u, v, second, third, firstRun, secondRun, thirdRun⟩
  obtain ⟨gate⟩ := entry.gate scanned scannedRun
  obtain ⟨gated, rawGate, gatePC, gateSP, gateConn, gateMinimum, gateIndex, gateMem⟩ :=
    loss_gate_equal gate.mapping base sp conn (lossMinimum r) scanned gate.status gate.mode
      scannedPC scannedSP scannedConn scannedMinimum gate.sentinel gate.lossTest
      gate.rest.1 gate.rest.2.1 gate.rest.2.2.1 gate.rest.2.2.2
  have gateRun := rawGate
  rw [gate.stateVisible] at gateRun
  have dispatchedPC : gated.regs.get? .PC = some (atOffset base (if stopsAtLoss r then 240 else 72)) := by
    simpa only [gate.stateVisible, stopsAtLoss] using gatePC
  by_cases stop : stopsAtLoss r
  · have pc : gated.regs.get? .PC = some (atOffset base 240) := by
      simpa only [if_pos stop] using dispatchedPC
    refine ⟨gated, scanned, gated, scannedRun, gateRun, gateMem, Or.inl ⟨stop, rfl⟩, pc, ?_, gateSP, gateConn⟩
    have chosen : choose r = lossMinimum r := if_pos stop
    rw [chosen]
    exact gateMinimum
  · have pc : gated.regs.get? .PC = some (atOffset base 72) := by
      simpa only [if_neg stop] using dispatchedPC
    have noLoss : lossMinimum r = unset := Classical.byContradiction (fun h => stop (Or.inl h))
    have active : (mappedBytes gate.mapping (conn + 8) 8).toNat < 3 := by
      rw [gate.stateVisible]
      exact Nat.lt_of_not_ge (fun h => stop (Or.inr h))
    obtain ⟨probe⟩ := entry.probe scanned gated stop scannedRun gateRun
    obtain ⟨p0, p1, probed, pSecond, pThird, pFirstRun, pSecondRun, pThirdRun,
      probePC, probeMinimumWord, probeIndex, probeSP, probeConn⟩ :=
      probe_scan_equal base sp conn clock r gated pc gateSP gateConn (gateIndex noLoss active)
        (gateMinimum.trans (congrArg some noLoss)) probe.start probe.second probe.third
    have probeRun : ProbeScanFetched base sp conn clock r gated probed probe :=
      ⟨p0, p1, pSecond, pThird, pFirstRun, pSecondRun, pThirdRun⟩
    obtain ⟨anti⟩ := entry.anti gated probed probe probeRun
    obtain ⟨t, antiRun⟩ := anti_dispatch_equal base sp conn clock (probeMinimum r) probed r
      probePC probeSP probeConn probeIndex probeMinimumWord anti
    have facts := antiRun
    obtain ⟨_, _, _, _, finalPC, finalMinimum, finalSP, finalConn⟩ := facts
    have chosen : choose r = postProbeDeadline r (probeMinimum r) := if_neg stop
    refine ⟨t, scanned, gated, scannedRun, gateRun, gateMem, Or.inr ⟨stop, probed, probe, probeRun, antiRun⟩,
      finalPC, ?_, finalSP, finalConn⟩
    rw [chosen]
    exact finalMinimum

end Quic.SetLossTimer.RISCV64
