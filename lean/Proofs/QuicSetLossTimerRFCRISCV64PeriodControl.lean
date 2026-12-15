import Proofs.QuicSetLossTimerRFCRISCV64Passive
import Expected.QuicSetLossTimerRFCRISCV64PeriodControl
import Proofs.QuicCloseTimerRISCV64SuffixSteps

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)
open Quic.CloseTimer.RISCV64 (executeBranch branchCond)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem period_branch_equal : PeriodBranchExpected := by
  intro mapping base value s initial off pc target next stage atPC atValue aligned targetAligned
    feature stageFeature grant
  let instr := instruction.C_BNEZ (3, .Cregidx 2)
  let after := if value = 0 then stage else put stage .nextPC target
  let dst := if value = 0 then next else target
  have stagePC : stage.regs.get? .PC = some pc :=
    (read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans atPC
  have stageStatus : stage.regs.get? .x10 = some value :=
    (read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)).trans atValue
  have source : (rX_bits (.Regidx 10)).run stage = .ok value stage := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read stage .x10 _ stageStatus
  have execution : (execute instr).run stage = .ok (.Retire_Success ()) after := by
    change (execute_BTYPE 6 (.Regidx 0) (.Regidx 10) .BNE).run stage = _
    have effect := executeBranch stage pc 6 (.Regidx 10) (.Regidx 0) value 0 stagePC
      source rfl targetAligned stageFeature .BNE (Or.inr (.inr (.inr rfl)))
    have eq : pc + sign_extend (m := 64) (6 : BitVec 13) = target := rfl
    rw [eq] at effect
    unfold after
    by_cases zero : value = 0
    · simpa [branchCond, zero] using effect
    · simpa [branchCond, zero] using effect
  have atNext : after.regs.get? .nextPC = some dst := by
    unfold after dst
    split <;> exact read_put _ _ _
  have fetch := fetch_from_mapping pc (halfword off) (halfword (off + 2)) atPC aligned feature
    (initialFetchGranules_to_fetchGranules grant)
  have compressed : isRVC (halfword off) = true := by cases initial <;> decide
  rw [if_pos compressed] at fetch
  have decoded : (encdec_compressed_backwards (halfword off)).run s = .ok instr s := by
    unfold instr off
    cases initial <;> unfold encdec_compressed_backwards <;>
      simp (config := {decide := true}) only [↓run_bind, ↓run_pure, feature,
        ↓reduceIte] <;> rfl
  have obs : observe base s = some (pc, none, none) := by
    unfold observe
    rw [atPC]
    have delta : (pc - base).toNat = off :=
      Quic.CloseTimer.RISCV64.delta base off (by cases initial <;> decide)
    simp only [bind, Option.bind, delta]
    cases initial <;> rfl
  refine ⟨put after .PC dst, .next obs (retire_compressed execute _ instr pc dst atPC
    fetch decoded execution atNext) (by first | (apply Unchanged.putReg (by decide); unfold after; split <;> keepRegisters) | keepRegisters) (.done _), ?_⟩
  unfold after dst
  split <;> rfl

theorem period_jump_equal : PeriodJumpExpected := by
  intro mapping base s initial off pc target stage atPC aligned targetAligned feature stageFeature grant
  let instr := instruction.C_J 2
  let after := put stage .nextPC target
  have stagePC : stage.regs.get? .PC = some pc :=
    (read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans atPC
  have readNext : (get_next_pc ()).run stage = .ok (pc + 2) stage :=
    run_read stage .nextPC _ (read_put _ _ _)
  have execution : (execute instr).run stage = .ok (.Retire_Success ()) after := by
    change (execute_JAL 4 (.Regidx 0)).run stage = _
    have resolved : pc + sign_extend (m := 64) (4 : BitVec 21) = target := rfl
    simp only [execute_JAL, run_bind, run_pure, readNext, run_read stage .PC pc stagePC, resolved,
      permit_jump stage _ targetAligned stageFeature]
    rfl
  have fetch := fetch_from_mapping pc (halfword off) (halfword (off + 2)) atPC aligned feature
    (initialFetchGranules_to_fetchGranules grant)
  have compressed : isRVC (halfword off) = true := by cases initial <;> decide
  rw [if_pos compressed] at fetch
  have decoded : (encdec_compressed_backwards (halfword off)).run s = .ok instr s := by
    unfold instr off
    cases initial <;> unfold encdec_compressed_backwards <;>
      simp (config := {decide := true}) only [↓run_bind, ↓run_pure, feature, ↓reduceIte] <;> rfl
  have obs : observe base s = some (pc, none, none) := by
    unfold observe
    rw [atPC]
    have delta : (pc - base).toNat = off :=
      Quic.CloseTimer.RISCV64.delta base off (by cases initial <;> decide)
    simp only [bind, Option.bind, delta]
    cases initial <;> rfl
  exact ⟨_, .next obs (retire_compressed execute _ instr pc target atPC fetch decoded execution
    (read_put _ _ _)) (by first | (apply Unchanged.putReg (by decide); unfold after; split <;> keepRegisters) | keepRegisters) (.done _), rfl⟩

end Quic.SetLossTimer.RFC9002.RISCV64
