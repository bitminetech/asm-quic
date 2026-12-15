import Proofs.QuicSetLossTimerRFCRISCV64Passive
import Expected.QuicSetLossTimerRFCRISCV64Restore
import Proofs.QuicCloseTimerRISCV64SuffixSteps

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)
open Quic.CloseTimer.RISCV64 (decodeRegister executeLoad)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem saveIndex (i : Fin 5) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  have bounds := i.isLt
  simp only [Fin.ext_iff]
  omega

theorem restore_equal : RestoreExpected := by
  intro mapping base sp value s i pc next stage atPC atSP aligned feature grab read
  let after := restored i stage value
  let t := put after .PC next
  let inst := instruction.C_LDSP (BitVec.ofNat 6 i.val, .Regidx (savedRegister i))
  have nextAdd : pc + 2#64 = next := by
    unfold pc next
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have effect : (execute inst).run stage = .ok (.Retire_Success ()) after := by
    rcases saveIndex i with eq | eq | eq | eq | eq <;> subst i
    · change (execute_LOAD 0 (.Regidx 2) (.Regidx 1) false 8).run stage =
        .ok (.Retire_Success ()) (put stage .x1 value)
      exact executeLoad stage (put stage .x1 value) (.Regidx 2) (.Regidx 1) 0
        value read rfl
    · change (execute_LOAD 8 (.Regidx 2) (.Regidx 18) false 8).run stage =
        .ok (.Retire_Success ()) (put stage .x18 value)
      exact executeLoad stage (put stage .x18 value) (.Regidx 2) (.Regidx 18) 8
        value read rfl
    · change (execute_LOAD 16 (.Regidx 2) (.Regidx 19) false 8).run stage =
        .ok (.Retire_Success ()) (put stage .x19 value)
      exact executeLoad stage (put stage .x19 value) (.Regidx 2) (.Regidx 19) 16
        value read rfl
    · change (execute_LOAD 24 (.Regidx 2) (.Regidx 20) false 8).run stage =
        .ok (.Retire_Success ()) (put stage .x20 value)
      exact executeLoad stage (put stage .x20 value) (.Regidx 2) (.Regidx 20) 24
        value read rfl
    · change (execute_LOAD 32 (.Regidx 2) (.Regidx 9) false 8).run stage =
        .ok (.Retire_Success ()) (put stage .x9 value)
      exact executeLoad stage (put stage .x9 value) (.Regidx 2) (.Regidx 9) 32
        value read rfl
  have nextPC : after.regs.get? .nextPC = some next := by
    rcases saveIndex i with eq | eq | eq | eq | eq <;> subst i <;>
      apply Eq.trans (read_put_other _ _ _ _ (by decide)) (read_put _ _ _)
  have compressed : isRVC (halfword (restoreOffset i)) = true := by
    rcases saveIndex i with eq | eq | eq | eq | eq <;> subst i <;> decide
  have fetch := fetch_from_mapping pc (halfword (restoreOffset i)) (halfword (restoreOffset i + 2)) atPC
    aligned feature (initialFetchGranules_to_fetchGranules grab)
  rw [if_pos compressed] at fetch
  have decoded : (encdec_compressed_backwards (halfword (restoreOffset i))).run s = .ok inst s := by
    unfold inst
    rcases saveIndex i with eq | eq | eq | eq | eq <;> subst i <;>
      unfold encdec_compressed_backwards <;>
      simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister,
        feature, ↓reduceIte] <;> rfl
  have event : observe base s = some (pc, some (stackSlot sp i, 8), none) := by
    unfold observe
    rw [atPC]
    have delta : (pc - base).toNat = restoreOffset i :=
      Quic.CloseTimer.RISCV64.delta base (restoreOffset i) (by have h := i.isLt; unfold restoreOffset; omega)
    simp only [bind, Option.bind, delta]
    rcases saveIndex i with eq | eq | eq | eq | eq <;> subst i <;> simp [restoreOffset, stackSlot, atSP] <;> rfl
  have retired := retire_compressed (after := after) execute _ inst pc next atPC fetch decoded
  rw [nextAdd] at retired
  exact ⟨t, .next event (retired effect nextPC) (by apply Unchanged.putReg (by decide); unfold after restored; split <;> keepRegisters) (.done t), rfl⟩

theorem restore_mapped_equal : RestoreMappedExpected := by
  intro mapping base sp s i status mode pc next stage addr atPC atSP aligned feature fetch
    unmasked mstatus mprv user translated ram alignment
  have atStageSP : stage.regs.get? .x2 = some sp :=
    (read_put_other _ _ _ _ (by decide : Register.x2 ≠ .nextPC)).trans atSP
  have source : (rX_bits (.Regidx 2)).run stage = .ok sp stage := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read stage .x2 sp atStageSP
  exact restore_equal mapping base sp _ s i atPC atSP aligned feature fetch
    (registerWordRead _ source unmasked status mode mstatus mprv user translated ram alignment)

end Quic.SetLossTimer.RFC9002.RISCV64
