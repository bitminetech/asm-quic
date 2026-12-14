import Proofs.QuicSetLossTimerRFCRISCV64Passive
import Expected.QuicSetLossTimerRFCRISCV64StackRelease
import Proofs.QuicCloseTimerRISCV64Prefix

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)
open Quic.CloseTimer.RISCV64 (add_immediate)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem stack_release_equal : StackReleaseExpected := by
  intro mapping base stack s pc sp aligned feature grant
  let here := base + 344
  let next := base + 346
  let stage := put s .nextPC next
  let after := put stage .x2 (stack + 64)
  let t := put after .PC next
  have atSP : stage.regs.get? .x2 = some stack :=
    (read_put_other _ _ _ _ (by decide : Register.x2 ≠ .nextPC)).trans sp
  have readSP : (rX_bits (.Regidx 2)).run stage = .ok stack stage := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read stage .x2 stack atSP
  have exec : (execute (.C_ADDI16SP 4)).run stage = .ok (.Retire_Success ()) after := by
    change (execute_ITYPE 64 (.Regidx 2) (.Regidx 2) .ADDI).run stage = _
    exact add_immediate 64 _ _ stack readSP rfl
  have nextPC : after.regs.get? .nextPC = some next :=
    (read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x2)).trans (read_put _ _ _)
  have fetch := fetch_from_mapping here (halfword 344) (halfword 346) pc aligned feature (initialFetchGranules_to_fetchGranules grant)
  have isCompressed : isRVC (halfword 344) = true := by decide
  rw [if_pos isCompressed] at fetch
  have decoded : (encdec_compressed_backwards (halfword 344)).run s = .ok (.C_ADDI16SP 4) s := by
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, feature, ↓reduceIte]
    rfl
  have event : observe base s = some (here, none, none) := by
    unfold observe
    rw [pc]
    have delta : (base + 344 - base).toNat = 344 := Quic.CloseTimer.RISCV64.delta base 344 (by decide)
    simp only [bind, Option.bind, delta]
    rfl
  have nextAdd : here + 2#64 = next := by
    unfold here next
    bv_omega
  have retired := retire_compressed (after := after) execute _ _ here next pc fetch decoded
  rw [nextAdd] at retired
  exact ⟨t, .next event (retired exec nextPC) (by keepRegisters) (.done t), rfl⟩

end Quic.SetLossTimer.RFC9002.RISCV64
