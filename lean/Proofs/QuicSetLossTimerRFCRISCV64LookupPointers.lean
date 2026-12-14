import Proofs.QuicSetLossTimerRFCRISCV64Passive
import Expected.QuicSetLossTimerRFCRISCV64LookupPointers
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

private theorem pointerIndex (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  have bounds := i.isLt
  simp only [Fin.ext_iff]
  omega

theorem lookup_pointers_equal : LookupPointersExpected := by
  intro mapping base sp s i off pc next stage atPC atSP aligned feature grant
  let after := lookupPointer i stage sp
  let t := put after .PC next
  let instr : instruction := if i.val % 2 = 0 then .C_ADDI4SPN (.Cregidx 2, 12)
    else .C_ADDI4SPN (.Cregidx 3, 14)
  have nextAdd : pc + 2#64 = next := by
    unfold pc next
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have stageSP : stage.regs.get? .x2 = some sp :=
    (read_put_other _ _ _ _ (by decide : Register.x2 ≠ .nextPC)).trans atSP
  have source : (rX_bits (.Regidx 2)).run stage = .ok sp stage := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read stage .x2 sp stageSP
  have effect : (execute instr).run stage = .ok (.Retire_Success ()) after := by
    rcases pointerIndex i with eq | eq | eq | eq <;> subst i
    · exact add_immediate 48 (.Regidx 2) (.Regidx 10) sp source rfl
    · exact add_immediate 56 (.Regidx 2) (.Regidx 11) sp source rfl
    · exact add_immediate 48 (.Regidx 2) (.Regidx 10) sp source rfl
    · exact add_immediate 56 (.Regidx 2) (.Regidx 11) sp source rfl
  have atNext : after.regs.get? .nextPC = some next := by
    rcases pointerIndex i with eq | eq | eq | eq <;> subst i <;>
      exact (read_put_other _ _ _ _ (by decide : Register.nextPC ≠ _)).trans (read_put _ _ _)
  have compressed : isRVC (halfword off) = true := by
    rcases pointerIndex i with eq | eq | eq | eq <;> subst i <;> decide
  have fetched := fetch_from_mapping pc (halfword off) (halfword (off + 2)) atPC
    aligned feature (initialFetchGranules_to_fetchGranules grant)
  rw [if_pos compressed] at fetched
  have decoded : (encdec_compressed_backwards (halfword off)).run s = .ok instr s := by
    unfold instr off
    rcases pointerIndex i with eq | eq | eq | eq <;> subst i <;>
      unfold encdec_compressed_backwards <;>
      simp (config := {decide := true}) only [↓run_bind, ↓run_pure, feature,
        ↓reduceIte] <;> rfl
  have obs : observe base s = some (pc, none, none) := by
    unfold observe
    rw [atPC]
    have delta : (pc - base).toNat = off := Quic.CloseTimer.RISCV64.delta base off (by
      rcases pointerIndex i with eq | eq | eq | eq <;> subst i <;> decide)
    simp only [bind, Option.bind, delta]
    rcases pointerIndex i with eq | eq | eq | eq <;> subst i <;> rfl
  have retired := retire_compressed (after := after) execute _ instr pc next atPC fetched decoded
  rw [nextAdd] at retired
  exact ⟨t, .next obs (retired effect atNext) (by apply Unchanged.putReg (by decide); unfold after lookupPointer; split <;> keepRegisters) (.done t), rfl⟩

end Quic.SetLossTimer.RFC9002.RISCV64
