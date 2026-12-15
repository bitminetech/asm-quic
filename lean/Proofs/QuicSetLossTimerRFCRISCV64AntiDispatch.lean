import Expected.QuicSetLossTimerRFCRISCV64AntiDispatch
import Proofs.QuicSetLossTimerRFCRISCV64AntiGate
import Proofs.QuicSetLossTimerRFCRISCV64AntiFinish
import Proofs.QuicSetLossTimerRFCRISCV64ProbePeriod
import Proofs.QuicSetLossTimerRFCRISCV64ProbeIteration

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

theorem anti_dispatch_equal : AntiDispatchExpected := by
  intro base sp conn clock app previous s i atPC atSP atConn atIndex atPrevious atApp entry
  obtain ⟨gated, gateRun, normalized, gateSP, gateConn, gateIndex, gatePrevious, _, gateMem⟩ :=
    anti_gate_equal entry.mapping base sp conn app previous i s atPC atSP atConn atIndex atPrevious atApp entry.gate
  by_cases fallback : needsFallback i previous
  · have pc : gated.regs.get? .PC = some (atOffset base 280) := by
      simpa only [if_pos fallback] using normalized
    obtain ⟨space, atSpace, ⟨periodEntry⟩⟩ := entry.computation gated fallback gateRun
    obtain ⟨computed, periodRun⟩ :=
      probe_period_equal base sp conn 3 space clock gated true i.recovery .initial pc gateSP gateConn
        gateIndex atSpace periodEntry
    have runFacts := periodRun
    obtain ⟨_, _, _, _, _, computedPC, result, computedSP, computedConn, _, _, _, _⟩ := runFacts
    obtain ⟨finished, finalPC, chosen, finalSP, finalConn, finalMem⟩ :=
      anti_finish_equal entry.mapping base (probeDeadline i.recovery .initial i.recovery.now) computed computedPC result
        (entry.finish gated computed space periodEntry fallback gateRun periodRun)
    refine ⟨_, gated, gateRun, gateMem, Or.inr ⟨fallback, space, computed, periodEntry, periodRun, finished, finalMem⟩,
      finalPC, ?_, finalSP.trans computedSP, finalConn.trans computedConn⟩
    simpa only [postProbeDeadline, if_pos fallback] using chosen
  · have pc : gated.regs.get? .PC = some (atOffset base 324) := by
      simpa only [if_neg fallback] using normalized
    refine ⟨gated, gated, gateRun, gateMem, Or.inl ⟨fallback, rfl⟩, pc, ?_, gateSP, gateConn⟩
    simpa only [postProbeDeadline, if_neg fallback] using gatePrevious

end Quic.SetLossTimer.RFC9002.RISCV64
