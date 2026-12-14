import Proofs.QuicSetLossTimerRFCRISCV64Passive
import Expected.QuicSetLossTimerRFCRISCV64Setup
import Proofs.QuicCloseTimerRISCV64Prefix

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)
open Quic.CloseTimer.RISCV64 (decodeRegister add_immediate)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem initIndex (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have bound := i.isLt
  simp only [Fin.ext_iff]
  omega

theorem init_equal : InitExpected := by
  intro mapping base conn s i pc next atPC readConn aligned feature grant
  let stage := put s .nextPC next
  let after := initEffect i stage conn
  let t := put after .PC next
  let instr : instruction := match i with
    | 0 => .C_MV (.Regidx 9, .Regidx 10)
    | 1 => .C_LI (-1, .Regidx 19)
    | _ => .C_LI (0, .Regidx 18)
  have nextAdd : pc + 2#64 = next := by
    unfold pc next
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have effect : (execute instr).run stage = .ok (.Retire_Success ()) after := by
    rcases initIndex i with eq | eq | eq <;> subst i
    · have connStage : stage.regs.get? .x10 = some conn :=
        (read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)).trans (readConn rfl)
      have source : (rX_bits (.Regidx 10)).run stage = .ok conn stage := by
        simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read stage .x10 conn connStage
      have zero : (rX_bits (.Regidx 0)).run stage = .ok 0 stage := rfl
      change (execute_RTYPE (.Regidx 10) (.Regidx 0) (.Regidx 9) .ADD).run stage = _
      simp only [execute_RTYPE, run_bind, source, zero]
      change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put stage .x9 (0#64 + conn)) = _
      rw [BitVec.zero_add]
      rfl
    · change (execute_ITYPE (-1) (.Regidx 0) (.Regidx 19) .ADDI).run stage = _
      exact add_immediate (-1) _ _ 0 rfl rfl
    · change (execute_ITYPE 0 (.Regidx 0) (.Regidx 18) .ADDI).run stage = _
      exact add_immediate 0 _ _ 0 rfl rfl
  have initNext : after.regs.get? .nextPC = some next := by
    rcases initIndex i with eq | eq | eq <;> subst i
    · exact (read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x9)).trans (read_put _ _ _)
    · exact (read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x19)).trans (read_put _ _ _)
    · exact (read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x18)).trans (read_put _ _ _)
  have compressed : isRVC (halfword (initOffset i)) = true := by
    rcases initIndex i with eq | eq | eq <;> subst i <;> decide
  have fetched := fetch_from_mapping pc (halfword (initOffset i)) (halfword (initOffset i + 2)) atPC
    aligned feature (initialFetchGranules_to_fetchGranules grant)
  rw [if_pos compressed] at fetched
  have decoded : (encdec_compressed_backwards (halfword (initOffset i))).run s = .ok instr s := by
    rcases initIndex i with eq | eq | eq <;> subst i <;>
      unfold encdec_compressed_backwards <;>
      simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister, feature, ↓reduceIte] <;> rfl
  have obs : observe base s = some (pc, none, none) := by
    unfold observe
    rw [atPC]
    have delta : (pc - base).toNat = initOffset i :=
      Quic.CloseTimer.RISCV64.delta base (initOffset i) (by
        rcases initIndex i with eq | eq | eq <;> subst i <;> decide)
    simp only [bind, Option.bind, delta]
    rcases initIndex i with eq | eq | eq <;> subst i <;> rfl
  have retired := retire_compressed (after := after) execute _ instr pc next atPC fetched decoded
  rw [nextAdd] at retired
  exact ⟨t, .next obs (retired effect initNext) (by apply Unchanged.putReg (by decide); unfold after initEffect; split <;> keepRegisters) (.done t), rfl⟩

end Quic.SetLossTimer.RFC9002.RISCV64
