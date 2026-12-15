import Proofs.QuicSetLossTimerRFCRISCV64Passive
import Expected.QuicSetLossTimerRFCRISCV64Mask
import Proofs.QuicCloseTimerRISCV64Prefix

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)
open Quic.CloseTimer.RISCV64 (decodeRegister pauseEnabled)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem mask_equal : MaskExpected := by
  intro mapping base value s initial pc atValue aligned feature noLanding grant
  let here := base + BitVec.ofNat 64 (maskOffset initial)
  let next := base + BitVec.ofNat 64 (maskOffset initial + 4)
  let stage := put s .nextPC next
  let after := put stage .x5 (value &&& 8)
  let t := put after .PC next
  have atStage : stage.regs.get? .x5 = some value :=
    (read_put_other _ _ _ _ (by decide : Register.x5 ≠ .nextPC)).trans atValue
  have source : (rX_bits (.Regidx 5)).run stage = .ok value stage := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read stage .x5 _ atStage
  have exec : (execute (.ITYPE (8, .Regidx 5, .Regidx 5, .ANDI))).run stage =
      .ok (.Retire_Success ()) after := by
    change (execute_ITYPE 8 (.Regidx 5) (.Regidx 5) .ANDI).run stage = _
    simp only [execute_ITYPE, run_bind, source]
    rfl
  have nextPC : after.regs.get? .nextPC = some next :=
    (read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x5)).trans (read_put _ _ _)
  have fetch := fetch_from_mapping here (halfword (maskOffset initial)) (halfword (maskOffset initial + 2)) pc aligned feature (initialFetchGranules_to_fetchGranules grant)
  have ordinary : isRVC (halfword (maskOffset initial)) ≠ true := by cases initial <;> decide
  rw [if_neg ordinary] at fetch
  have decoded : (encdec_backwards (halfword (maskOffset initial + 2) ++ halfword (maskOffset initial))).run s = .ok (.ITYPE (8, .Regidx 5, .Regidx 5, .ANDI)) s := by
    cases initial <;> unfold encdec_backwards <;>
      simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister,
        pauseEnabled, noLanding, ↓reduceIte] <;> rfl
  have event : observe base s = some (here, none, none) := by
    unfold observe
    rw [pc]
    have delta : (base + BitVec.ofNat 64 (maskOffset initial) - base).toNat = maskOffset initial := Quic.CloseTimer.RISCV64.delta base (maskOffset initial) (by cases initial <;> decide)
    simp only [bind, Option.bind, delta]
    cases initial <;> rfl
  have nextAdd : here + 4#64 = next := by
    unfold here next
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have retired := retire_base (after := after) execute _ _ here next pc fetch decoded
  rw [nextAdd] at retired
  exact ⟨t, .next event (retired exec nextPC) (by keepRegisters) (.done t), rfl⟩

end Quic.SetLossTimer.RFC9002.RISCV64
