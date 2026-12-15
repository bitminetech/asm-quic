import Proofs.QuicSetLossTimerRFCRISCV64Passive
import Expected.QuicSetLossTimerRFCRISCV64CreditTxAddress
import Proofs.QuicCloseTimerRISCV64Prefix

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)
open Quic.CloseTimer.RISCV64 (add_immediate decodeRegister pauseEnabled)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem credit_tx_address_equal : CreditTxAddressExpected := by
  intro mapping base conn s pc atConn aligned feature noLanding grant
  let here := base + 108
  let next := base + 112
  let stage := put s .nextPC next
  let after := put stage .x31 (conn + 2047)
  let t := put after .PC next
  have atStage : stage.regs.get? .x9 = some conn :=
    (read_put_other _ _ _ _ (by decide : Register.x9 ≠ .nextPC)).trans atConn
  have source : (rX_bits (.Regidx 9)).run stage = .ok conn stage := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read stage .x9 _ atStage
  have exec : (execute (.ITYPE (2047, .Regidx 9, .Regidx 31, .ADDI))).run stage =
      .ok (.Retire_Success ()) after := by
    change (execute_ITYPE 2047 (.Regidx 9) (.Regidx 31) .ADDI).run stage = _
    exact add_immediate 2047 _ _ conn source rfl
  have nextPC : after.regs.get? .nextPC = some next :=
    (read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x31)).trans (read_put _ _ _)
  have fetch := fetch_from_mapping here (halfword 108) (halfword 110) pc aligned feature (initialFetchGranules_to_fetchGranules grant)
  have ordinary : isRVC (halfword 108) ≠ true := by decide
  rw [if_neg ordinary] at fetch
  have decoded : (encdec_backwards (halfword 110 ++ halfword 108)).run s = .ok (.ITYPE (2047, .Regidx 9, .Regidx 31, .ADDI)) s := by
    unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister, pauseEnabled, noLanding, ↓reduceIte]
    rfl
  have event : observe base s = some (here, none, none) := by
    unfold observe
    rw [pc]
    have delta : (base + 108 - base).toNat = 108 := Quic.CloseTimer.RISCV64.delta base 108 (by decide)
    simp only [bind, Option.bind, delta]
    rfl
  have nextAdd : here + 4#64 = next := by
    unfold here next
    bv_omega
  have retired := retire_base (after := after) execute _ _ here next pc fetch decoded
  rw [nextAdd] at retired
  exact ⟨t, .next event (retired exec nextPC) (by keepRegisters) (.done t), rfl⟩

end Quic.SetLossTimer.RFC9002.RISCV64
