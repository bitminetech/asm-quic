import Proofs.QuicSetLossTimerRFCRISCV64Passive
import Expected.QuicSetLossTimerRFCRISCV64CreditCarry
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

theorem credit_carry_equal : CreditCarryExpected := by
  intro mapping base sent total s pc atSent atTotal aligned feature noLanding grant
  let here := base + 120
  let next := base + 124
  let stage := put s .nextPC next
  let after := put stage .x29 (if total.toNat < sent.toNat then 1 else 0)
  let t := put after .PC next
  have sourceSent : (rX_bits (.Regidx 5)).run stage = .ok sent stage := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read stage .x5 sent ((read_put_other _ _ _ _ (by decide : Register.x5 ≠ .nextPC)).trans atSent)
  have sourceTotal : (rX_bits (.Regidx 6)).run stage = .ok total stage := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read stage .x6 total ((read_put_other _ _ _ _ (by decide : Register.x6 ≠ .nextPC)).trans atTotal)
  have exec : (execute (.RTYPE (.Regidx 5, .Regidx 6, .Regidx 29, .SLTU))).run stage =
      .ok (.Retire_Success ()) after := by
    change (execute_RTYPE (.Regidx 5) (.Regidx 6) (.Regidx 29) .SLTU).run stage = _
    simp only [execute_RTYPE, run_bind, sourceTotal, sourceSent, run_pure]
    by_cases h : total.toNat < sent.toNat <;>
      simp [zopz0zI_u, Sail.BitVec.toNatInt, bool_to_bit, after, h] <;> rfl
  have nextPC : after.regs.get? .nextPC = some next :=
    (read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x29)).trans (read_put _ _ _)
  have fetch := fetch_from_mapping here (halfword 120) (halfword 122) pc aligned feature (initialFetchGranules_to_fetchGranules grant)
  have ordinary : isRVC (halfword 120) ≠ true := by decide
  rw [if_neg ordinary] at fetch
  have decoded : (encdec_backwards (halfword 122 ++ halfword 120)).run s = .ok (.RTYPE (.Regidx 5, .Regidx 6, .Regidx 29, .SLTU)) s := by
    unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister, pauseEnabled, noLanding, ↓reduceIte]
    rfl
  have event : observe base s = some (here, none, none) := by
    unfold observe
    rw [pc]
    have delta : (base + 120 - base).toNat = 120 := Quic.CloseTimer.RISCV64.delta base 120 (by decide)
    simp only [bind, Option.bind, delta]
    rfl
  have nextAdd : here + 4#64 = next := by
    unfold here next
    bv_omega
  have retired := retire_base (after := after) execute _ _ here next pc fetch decoded
  rw [nextAdd] at retired
  exact ⟨t, .next event (retired exec nextPC) (by keepRegisters) (.done t), rfl⟩

end Quic.SetLossTimer.RFC9002.RISCV64
