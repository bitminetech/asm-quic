import Proofs.QuicSetLossTimerRFCRISCV64Passive
import Expected.QuicSetLossTimerRFCRISCV64AckSentinel
import Proofs.QuicCloseTimerRISCV64Prefix

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)
open Quic.CloseTimer.RISCV64 (add_immediate decodeRegister)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem ack_sentinel_equal : AckSentinelExpected := by
  intro mapping base s pc aligned feature grant
  let here := base + 274
  let next := base + 276
  let stage := put s .nextPC next
  let after := put stage .x6 (-1)
  let t := put after .PC next
  have exec : (execute (.C_LI (-1, .Regidx 6))).run stage = .ok (.Retire_Success ()) after := by
    change (execute_ITYPE (-1) (.Regidx 0) (.Regidx 6) .ADDI).run stage = _
    exact add_immediate (-1) _ _ 0 rfl rfl
  have nextPC : after.regs.get? .nextPC = some next :=
    (read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x6)).trans (read_put _ _ _)
  have fetch := fetch_from_mapping here (halfword 274) (halfword 276) pc aligned feature (initialFetchGranules_to_fetchGranules grant)
  have isCompressed : isRVC (halfword 274) = true := by decide
  rw [if_pos isCompressed] at fetch
  have decoded : (encdec_compressed_backwards (halfword 274)).run s = .ok (.C_LI (-1, .Regidx 6)) s := by
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister, feature, ↓reduceIte]
    rfl
  have event : observe base s = some (here, none, none) := by
    unfold observe
    rw [pc]
    have delta : (base + 274 - base).toNat = 274 := Quic.CloseTimer.RISCV64.delta base 274 (by decide)
    simp only [bind, Option.bind, delta]
    rfl
  have nextAdd : here + 2#64 = next := by
    unfold here next
    bv_omega
  have retired := retire_compressed (after := after) execute _ _ here next pc fetch decoded
  rw [nextAdd] at retired
  exact ⟨t, .next event (retired exec nextPC) (by keepRegisters) (.done t), rfl⟩

end Quic.SetLossTimer.RFC9002.RISCV64
