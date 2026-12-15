import Expected.QuicSetLossTimerRFCRISCV64Amplification
import Proofs.QuicSetLossTimerRFCRISCV64CreditPrefix
import Proofs.QuicSetLossTimerRFCRISCV64CreditRun

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

set_option maxHeartbeats 800000
set_option maxRecDepth 10000

theorem amplification_equal : AmplificationExpected := by
  intro base conn i s pc connReg e
  obtain ⟨headRun, headPC, headSP, headConn, headIndex, headDeadline, headApp, headMem⟩ :=
    credit_prefix_equal e.mapping base conn e.roleStatus e.flagsStatus e.roleMode e.flagsMode s pc connReg
      e.prefixGrant.1 e.prefixGrant.2.1 e.prefixGrant.2.2.1 e.prefixGrant.2.2.2.1 e.prefixGrant.2.2.2.2
  have traceEq : creditPrefixTrace base conn (mappedBytes e.mapping (conn + 16) 8) =
      creditPrefixTrace base conn i.recovery.role := congrArg (creditPrefixTrace base conn) e.roleVisible
  rw [traceEq] at headRun
  let skip := i.recovery.role = 0 ∨ i.recovery.flags.getLsbD 5 = true
  have skipIff : (mappedBytes e.mapping (conn + 16) 8 = 0 ∨
      (mappedBytes e.mapping (conn + 72) 8).getLsbD 5 = true) ↔ skip := by
    rw [e.roleVisible, e.flagsVisible]
  by_cases h : i.recovery.role = 0 ∨ i.recovery.flags.getLsbD 5 = true
  · have noBlock : ¬amplificationBlocked i := by
      intro b
      rcases h with role | valid
      · exact b.1 role
      · rw [b.2.1] at valid
        cases valid
    rw [if_pos (skipIff.mpr h)] at headPC
    refine ⟨_, ?_, ?_, headSP, headConn, headIndex, headDeadline, headApp, headMem⟩
    · simpa only [creditTrace, if_pos h, List.append_nil] using headRun
    · simpa only [if_neg noBlock] using headPC
  · have noSkip : ¬ (mappedBytes e.mapping (conn + 16) 8 = 0 ∨
        (mappedBytes e.mapping (conn + 72) 8).getLsbD 5 = true) := fun test => h (skipIff.mp test)
    rw [if_neg noSkip] at headPC
    obtain ⟨a, b, c, d, f, g, j, k, l, m, n, o, q, u, v, w⟩ := e.serverGrant _ h headRun
    obtain ⟨bodyRun, bodyPC, bodySP, bodyConn, bodyIndex, bodyDeadline, bodyApp, bodyMem⟩ :=
      credit_run_equal e.mapping base conn e.rxStatus e.txStatus e.rxMode e.txMode _ headPC headConn
        a b c d f g j k l m n o q u v w
    have core : (3 * (mappedBytes e.mapping (conn + 0x930) 8).toNat <
        (mappedBytes e.mapping (conn + 0x938) 8).toNat + datagramSize) ↔ amplificationBlocked i := by
      rw [e.rxVisible, e.txVisible]
      have server : i.recovery.role ≠ 0 := fun r => h (.inl r)
      have unvalidated : i.recovery.flags.getLsbD 5 = false := by
        cases test : i.recovery.flags.getLsbD 5
        · rfl
        · exact (h (.inr test)).elim
      exact ⟨fun test => ⟨server, unvalidated, test⟩, fun b => b.2.2⟩
    refine ⟨_, ?_, ?_, bodySP.trans headSP, bodyConn, bodyIndex.trans headIndex,
      bodyDeadline.trans headDeadline, bodyApp.trans headApp, bodyMem.trans headMem⟩
    · have trace : creditRunTrace base conn (mappedBytes e.mapping (conn + 0x930) 8)
          (mappedBytes e.mapping (conn + 0x938) 8) = creditRunTrace base conn i.received i.transmitted := by
        rw [e.rxVisible, e.txVisible]
      simpa only [creditTrace, if_neg h, trace] using headRun.append bodyRun
    · by_cases blocked : amplificationBlocked i
      · rw [if_pos (core.mpr blocked)] at bodyPC
        simpa only [if_pos blocked] using bodyPC
      · rw [if_neg (fun b => blocked (core.mp b))] at bodyPC
        simpa only [if_neg blocked] using bodyPC

end Quic.SetLossTimer.RFC9002.RISCV64
