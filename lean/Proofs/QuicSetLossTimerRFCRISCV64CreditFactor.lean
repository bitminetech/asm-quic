import Proofs.QuicSetLossTimerRFCRISCV64Passive
import Expected.QuicSetLossTimerRFCRISCV64CreditFactor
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

theorem credit_factor_equal : CreditFactorExpected := by
  intro mapping base s pc aligned feature grant
  let here := base + 98
  let next := base + 100
  let stage := put s .nextPC next
  let after := put stage .x6 (3)
  let t := put after .PC next
  have exec : (execute (.C_LI (3, .Regidx 6))).run stage = .ok (.Retire_Success ()) after := by
    change (execute_ITYPE (3) (.Regidx 0) (.Regidx 6) .ADDI).run stage = _
    exact add_immediate (3) _ _ 0 rfl rfl
  have nextPC : after.regs.get? .nextPC = some next :=
    (read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x6)).trans (read_put _ _ _)
  have fetch := fetch_from_mapping here (halfword 98) (halfword 100) pc aligned feature (initialFetchGranules_to_fetchGranules grant)
  have isCompressed : isRVC (halfword 98) = true := by decide
  rw [if_pos isCompressed] at fetch
  have decoded : (encdec_compressed_backwards (halfword 98)).run s = .ok (.C_LI (3, .Regidx 6)) s := by
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister, feature, ↓reduceIte]
    rfl
  have event : observe base s = some (here, none, none) := by
    unfold observe
    rw [pc]
    have delta : (base + 98 - base).toNat = 98 := Quic.CloseTimer.RISCV64.delta base 98 (by decide)
    simp only [bind, Option.bind, delta]
    rfl
  have nextAdd : here + 2#64 = next := by
    unfold here next
    bv_omega
  have retired := retire_compressed (after := after) execute _ _ here next pc fetch decoded
  rw [nextAdd] at retired
  exact ⟨t, .next event (retired exec nextPC) (by keepRegisters) (.done t), rfl⟩

end Quic.SetLossTimer.RFC9002.RISCV64
