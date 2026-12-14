import Proofs.QuicSetLossTimerRFCRISCV64Passive
import Expected.QuicSetLossTimerRFCRISCV64Return
import Proofs.QuicCloseTimerRISCV64Prefix

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)
open Quic.CloseTimer.RISCV64 (decodeRegister)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem return_equal : ReturnExpected := by
  intro mapping base continuation s pc stage atPC atLink aligned targetAligned
    feature stageFeature noLanding grab
  let after := put stage .nextPC continuation
  let t := put after .PC continuation
  have stageLink : stage.regs.get? .x1 = some continuation :=
    (read_put_other _ _ _ _ (by decide : Register.x1 ≠ .nextPC)).trans atLink
  have fetch := fetch_from_mapping pc (halfword 346) 0x0013 atPC aligned feature
    (initialFetchGranules_to_fetchGranules grab)
  rw [if_pos (by decide : isRVC (halfword 346) = true)] at fetch
  have decoded : (encdec_compressed_backwards (halfword 346)).run s = .ok (.C_JR (.Regidx 1)) s := by
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister,
      feature, ↓reduceIte]
    rfl
  have effect : (execute (.C_JR (.Regidx 1))).run stage = .ok (.Retire_Success ()) after :=
    run_link_return stage continuation (pc + 2) stageLink (read_put _ _ _)
      targetAligned stageFeature noLanding
  have obs : observe base s = some (pc, none, none) := by
    unfold observe
    rw [atPC]
    have delta : (pc - base).toNat = 346 :=
      Quic.CloseTimer.RISCV64.delta base 346 (by decide)
    simp only [bind, Option.bind, delta]
    rfl
  exact ⟨t, .next obs (retire_compressed execute _ _ pc continuation atPC fetch decoded effect
    (read_put _ _ _)) (by keepRegisters) (.done t), rfl⟩

end Quic.SetLossTimer.RFC9002.RISCV64
