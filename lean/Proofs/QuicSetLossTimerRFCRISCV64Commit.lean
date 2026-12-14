import Proofs.QuicSetLossTimerRFCRISCV64Passive
import Expected.QuicSetLossTimerRFCRISCV64Commit
import Proofs.QuicCloseTimerRISCV64Prefix

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)
open Quic.CloseTimer.RISCV64 (decodeRegister run_store_word wordRegs pauseEnabled)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem commit_equal : CommitExpected := by
  intro mapping base conn value phy s pc next stage atPC atSP source aligned feature noLanding grab ram align
  let after := patchWord stage phy value
  let t := put after .PC next
  let inst := instruction.STORE (257, .Regidx 19, .Regidx 31, 8)
  have nextAdd : pc + 4#64 = next := by
    unfold pc next
    bv_omega
  have stageSP : stage.regs.get? .x31 = some (conn + 2047) :=
    (read_put_other _ _ _ _ (by decide : Register.x31 ≠ .nextPC)).trans atSP
  have pointer : (rX_bits (.Regidx 31)).run stage = .ok (conn + 2047) stage := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read stage .x31 _ stageSP
  have effect : (execute inst).run stage = .ok (.Retire_Success ()) after := by
    change (execute_STORE 257 (.Regidx 19) (.Regidx 31) 8).run stage = _
    exact run_store_word _ 257 ram align _ pointer (by change conn + 2047 + 257 = conn + 2304; bv_omega) source
  have nextPC : after.regs.get? .nextPC = some next :=
    (congrArg (·.get? .nextPC) (wordRegs stage phy value)).trans (read_put _ _ _)
  have ordinary : isRVC (halfword 328) ≠ true := by decide
  have fetch := fetch_from_mapping pc (halfword 328) (halfword 330) atPC
    aligned feature (initialFetchGranules_to_fetchGranules grab)
  rw [if_neg ordinary] at fetch
  have decoded : (encdec_backwards (halfword 330 ++ halfword 328)).run s = .ok inst s := by
    unfold inst
    unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister,
      noLanding, pauseEnabled, ↓reduceIte]
    rfl
  have event : observe base s = some (pc, none, some (conn + 2304, 8)) := by
    unfold observe
    rw [atPC]
    have delta : (pc - base).toNat = 328 :=
      Quic.CloseTimer.RISCV64.delta base 328 (by decide)
    simp only [bind, Option.bind, delta]
    simp only [atSP]
    have ea : conn + 2047 + 257 = conn + 2304 := by bv_omega
    rw [ea]
    rfl
  have retired := retire_base (after := after) execute _ inst pc next atPC fetch decoded
  rw [nextAdd] at retired
  exact ⟨t, .next event (retired effect nextPC) (by keepRegisters) (.done t), rfl⟩

end Quic.SetLossTimer.RFC9002.RISCV64
