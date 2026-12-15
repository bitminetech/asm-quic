import Expected.QuicSetLossTimerRFCRISCV64PeriodSetup
import Proofs.QuicSetLossTimerRFCRISCV64Scalar
import Proofs.QuicSetLossTimerRFCRISCV64ScratchStore
import Proofs.QuicSetLossTimerRFCRISCV64CommitBlock
import Proofs.QuicCloseTimerRISCV64Prefix

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)
open Quic.CloseTimer.RISCV64 (wordRegs)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem period_setup_equal : PeriodSetupExpected := by
  intro mapping base sp conn index physical s fallback off moved selected saved input prepared
    atPC atSP atConn atIndex moveGrant selectGrant saveGrant inputGrant outputGrant scratch aligned
  have readConn : (stageAt s base (off + 2)).regs.get? .x9 = some conn :=
    (read_put_other _ _ _ _ (by decide : Register.x9 ≠ .nextPC)).trans atConn
  have runConn : (rX_bits (.Regidx 9)).run (stageAt s base (off + 2)) =
      .ok conn (stageAt s base (off + 2)) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x9 _ readConn
  have movedRun : Fetched base s [(atOffset base off, none, none)] moved := by
    let i : Fin 33 := if fallback then 24 else 12
    have step := scalar_equal mapping base conn 0 s i
    cases fallback <;> simp only [i, Bool.false_eq_true, if_true, if_false, scalarSite, BitVec.add_assoc] at step <;>
      obtain ⟨_, trace, rfl⟩ :=
        step atPC runConn rfl moveGrant.aligned moveGrant.compressed moveGrant.fetched <;>
      exact trace
  have movedPC : moved.regs.get? .PC = some (atOffset base (off + 2)) := read_put _ _ _
  have readIndex : (stageAt moved base (off + 4)).regs.get? .x18 = some index := by
    simp (disch := decide) only [moved, periodConn, registerAt, setPC, stageAt, read_put_other, atIndex]
  have runIndex : (rX_bits (.Regidx 18)).run (stageAt moved base (off + 4)) =
      .ok index (stageAt moved base (off + 4)) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x18 _ readIndex
  have selectRun : Fetched base moved [(atOffset base (off + 2), none, none)] selected := by
    cases fallback
    · have step := scalar_equal mapping base index 0 moved 13
      simp only [scalarSite, BitVec.add_assoc] at step
      obtain ⟨_, trace, rfl⟩ :=
        step movedPC runIndex rfl selectGrant.aligned selectGrant.compressed selectGrant.fetched
      exact trace
    · have step := scalar_equal mapping base 0 0 moved 25
      simp only [scalarSite, BitVec.add_assoc] at step
      obtain ⟨_, trace, rfl⟩ :=
        step movedPC rfl rfl selectGrant.aligned selectGrant.compressed selectGrant.fetched
      exact trace
  have selectedPC : selected.regs.get? .PC = some (atOffset base (off + 4)) := read_put _ _ _
  have selectedSP : selected.regs.get? .x2 = some sp := by
    simp (disch := decide) only [selected, periodIndex, periodConn, registerAt, setPC, stageAt,
      read_put_other, atSP]
  have spillInput : (stageAt selected base (off + 6)).regs.get? .x11 = some (periodSpace fallback index) := by
    simp (disch := decide) only [selected, periodIndex, registerAt, setPC, stageAt, read_put_other, read_put]
  have spillValue : (rX_bits (.Regidx 11)).run (stageAt selected base (off + 6)) =
      .ok (periodSpace fallback index) (stageAt selected base (off + 6)) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x11 _ spillInput
  have savedRun : Fetched base selected [(atOffset base (off + 4), none, some (sp + 48, 8))] saved := by
    let i : Fin 4 := if fallback then 3 else 2
    have step := scratch_store_equal mapping base sp (periodSpace fallback index) physical selected i
    cases fallback <;> simp only [i, Bool.false_eq_true, if_true, if_false] at step <;>
      obtain ⟨_, trace, rfl⟩ := step selectedPC selectedSP spillValue saveGrant.aligned
        saveGrant.compressed saveGrant.fetched scratch aligned <;>
      exact trace
  have savedPC : saved.regs.get? .PC = some (atOffset base (off + 6)) := read_put _ _ _
  have savedSP : saved.regs.get? .x2 = some sp := by
    simp (disch := decide) only [saved, periodSaved, setPC, stageAt, read_put_other, wordRegs]
    exact selectedSP
  have getSp : ∀ next, (rX_bits (.Regidx 2)).run (stageAt saved base next) =
      .ok sp (stageAt saved base next) := by
    intro next
    have reg : (stageAt saved base next).regs.get? .x2 = some sp :=
      (read_put_other _ _ _ _ (by decide : Register.x2 ≠ .nextPC)).trans savedSP
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x2 _ reg
  have inputRun : Fetched base saved [(atOffset base (off + 6), none, none)] input := by
    let i : Fin 33 := if fallback then 26 else 14
    have step := scalar_equal mapping base sp 0 saved i
    cases fallback <;> simp only [i, Bool.false_eq_true, if_true, if_false, scalarSite, BitVec.add_assoc] at step <;>
      obtain ⟨_, trace, rfl⟩ := step savedPC (getSp (off + 8)) rfl inputGrant.aligned
        inputGrant.compressed inputGrant.fetched <;>
      exact trace
  have inputPC : input.regs.get? .PC = some (atOffset base (off + 8)) := read_put _ _ _
  have inputSP : (stageAt input base (off + 10)).regs.get? .x2 = some sp := by
    simp (disch := decide) only [input, periodInput, registerAt, setPC, stageAt, read_put_other]
    exact savedSP
  have readSP : (rX_bits (.Regidx 2)).run (stageAt input base (off + 10)) =
      .ok sp (stageAt input base (off + 10)) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x2 _ inputSP
  have outputRun : Fetched base input [(atOffset base (off + 8), none, none)] prepared := by
    let i : Fin 33 := if fallback then 27 else 15
    have step := scalar_equal mapping base sp 0 input i
    cases fallback <;> simp only [i, Bool.false_eq_true, if_true, if_false, scalarSite, BitVec.add_assoc] at step <;>
      obtain ⟨_, trace, rfl⟩ := step inputPC readSP rfl outputGrant.aligned outputGrant.compressed
        outputGrant.fetched <;>
      exact trace
  refine ⟨movedRun.append (selectRun.append (savedRun.append (inputRun.append outputRun))),
    read_put _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  all_goals simp (disch := decide) only [prepared, periodPrepared, periodInput, periodSaved, periodIndex,
    periodConn, registerAt, setPC, stageAt, read_put_other, read_put, wordRegs, atSP, atConn, atIndex]

end Quic.SetLossTimer.RFC9002.RISCV64
