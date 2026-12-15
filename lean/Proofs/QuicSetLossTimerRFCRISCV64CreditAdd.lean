import Proofs.QuicSetLossTimerRFCRISCV64Passive
import Expected.QuicSetLossTimerRFCRISCV64CreditAdd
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

theorem credit_add_equal : CreditAddExpected := by
  intro mapping base conn s pc atConn aligned feature noLanding grant
  let here := base + 116
  let next := base + 120
  let stage := put s .nextPC next
  let after := put stage .x6 (conn + 1200)
  let t := put after .PC next
  have atStage : stage.regs.get? .x5 = some conn :=
    (read_put_other _ _ _ _ (by decide : Register.x5 ≠ .nextPC)).trans atConn
  have source : (rX_bits (.Regidx 5)).run stage = .ok conn stage := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read stage .x5 _ atStage
  have exec : (execute (.ITYPE (1200, .Regidx 5, .Regidx 6, .ADDI))).run stage =
      .ok (.Retire_Success ()) after := by
    change (execute_ITYPE 1200 (.Regidx 5) (.Regidx 6) .ADDI).run stage = _
    exact add_immediate 1200 _ _ conn source rfl
  have nextPC : after.regs.get? .nextPC = some next :=
    (read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x6)).trans (read_put _ _ _)
  have fetch := fetch_from_mapping here (halfword 116) (halfword 118) pc aligned feature (initialFetchGranules_to_fetchGranules grant)
  have ordinary : isRVC (halfword 116) ≠ true := by decide
  rw [if_neg ordinary] at fetch
  have decoded : (encdec_backwards (halfword 118 ++ halfword 116)).run s = .ok (.ITYPE (1200, .Regidx 5, .Regidx 6, .ADDI)) s := by
    unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister, pauseEnabled, noLanding, ↓reduceIte]
    rfl
  have event : observe base s = some (here, none, none) := by
    unfold observe
    rw [pc]
    have delta : (base + 116 - base).toNat = 116 := Quic.CloseTimer.RISCV64.delta base 116 (by decide)
    simp only [bind, Option.bind, delta]
    rfl
  have nextAdd : here + 4#64 = next := by
    unfold here next
    bv_omega
  have retired := retire_base (after := after) execute _ _ here next pc fetch decoded
  rw [nextAdd] at retired
  exact ⟨t, .next event (retired exec nextPC) (by keepRegisters) (.done t), rfl⟩

end Quic.SetLossTimer.RFC9002.RISCV64
