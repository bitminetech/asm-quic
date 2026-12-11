import Expected.QuicSetLossTimerRISCV64AntiDispatch
import Proofs.QuicSetLossTimerRISCV64AntiGate
import Proofs.QuicSetLossTimerRISCV64AntiFinish
import Proofs.QuicSetLossTimerRISCV64ProbePeriod
import Proofs.QuicSetLossTimerRISCV64ProbeIteration

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

theorem anti_dispatch_equal : AntiDispatchExpected := by
  intro base sp conn clock previous s r atPC atSP atConn atIndex atPrevious entry
  have grant := entry.gate
  obtain ⟨gated, rawGate, gatePC, gateSP, gateConn, gatePrevious, gateIndex, _, gateMem⟩ :=
    anti_gate_equal entry.mapping base sp conn previous s entry.roleStatus entry.flagStatus entry.roleMode
      entry.flagMode atPC atSP atConn atPrevious grant.2.2.1 grant.2.2.2.1 grant.2.2.2.2.1
      grant.2.2.2.2.2.1 grant.2.2.2.2.2.2.1 grant.2.2.2.2.2.2.2.1 grant.2.2.2.2.2.2.2.2
  have gateRun := rawGate
  rw [grant.1] at gateRun
  have clear : r.flags &&& (8 : Word) = (0 : Word) ↔ r.confirmed = false := confirmation_mask r.flags
  have rule : (previous ≠ unset ∨ r.role ≠ (0 : Word) ∨ r.flags &&& (8 : Word) ≠ (0 : Word)) ↔
      ¬needsFallback r previous := by
    simp only [needsFallback, Ne, clear]
    constructor
    · intro rejected granted
      exact rejected.elim (fun h => h granted.1)
        (fun h => h.elim (fun role => role granted.2.1) (fun confirm => confirm granted.2.2))
    · intro rejected
      by_cases saved : previous = unset
      · by_cases client : r.role = (0 : Word)
        · exact Or.inr (Or.inr (fun confirm => rejected ⟨saved, client, confirm⟩))
        · exact Or.inr (Or.inl client)
      · exact Or.inl saved
  have normalized : gated.regs.get? .PC = some (atOffset base (if ¬needsFallback r previous then 240 else 196)) := by
    simpa only [grant.1, grant.2.1, rule] using gatePC
  by_cases fallback : needsFallback r previous
  · have pc : gated.regs.get? .PC = some (atOffset base 196) := by
      simpa only [not_not_intro fallback, if_false] using normalized
    obtain ⟨space, atSpace, ⟨periodEntry⟩⟩ := entry.computation gated fallback gateRun
    obtain ⟨computed, periodRun⟩ :=
      probe_period_equal base sp conn 3 space clock gated true r .initial pc gateSP gateConn
        (gateIndex.trans atIndex) atSpace periodEntry
    have runFacts := periodRun
    obtain ⟨_, _, _, _, _, computedPC, result, computedSP, computedConn, _, _, _, _⟩ := runFacts
    obtain ⟨finished, finalPC, chosen, finalSP, finalConn, finalMem⟩ :=
      anti_finish_equal entry.mapping base (probeDeadline r .initial r.now) computed computedPC result
        (entry.finish gated computed space periodEntry periodRun)
    refine ⟨_, gated, gateRun, gateMem, Or.inr ⟨fallback, space, computed, periodEntry, periodRun, finished, finalMem⟩,
      finalPC, ?_, finalSP.trans computedSP, finalConn.trans computedConn⟩
    simpa only [postProbeDeadline, if_pos fallback] using chosen
  · have pc : gated.regs.get? .PC = some (atOffset base 240) := by
      simpa only [fallback, if_true] using normalized
    refine ⟨gated, gated, gateRun, gateMem, Or.inl ⟨fallback, rfl⟩, pc, ?_, gateSP, gateConn⟩
    simpa only [postProbeDeadline, if_neg fallback] using gatePrevious

end Quic.SetLossTimer.RISCV64
