import Expected.QuicSetLossTimerRFCRISCV64LookupPrepare
import Proofs.QuicSetLossTimerRFCRISCV64Scalar
import Proofs.QuicSetLossTimerRFCRISCV64ScratchStore
import Proofs.QuicSetLossTimerRFCRISCV64LookupPointers
import Proofs.QuicSetLossTimerRFCRISCV64CommitBlock
import Proofs.QuicCloseTimerRISCV64Prefix

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)
open Quic.CloseTimer.RISCV64 (wordRegs)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem lookup_prepare_equal : LookupPrepareExpected := by
  intro mapping base sp physical index s probe off moved stored input prepared
    atPC atSP atIndex moveGrant storeGrant inputGrant outputGrant ram alignment
  have moveRegister : (stageAt s base (off + 2)).regs.get? .x18 = some index :=
    (read_put_other _ _ _ _ (by decide : Register.x18 ≠ .nextPC)).trans atIndex
  have moveSource : (rX_bits (.Regidx 18)).run (stageAt s base (off + 2)) =
      .ok index (stageAt s base (off + 2)) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read (stageAt s base (off + 2)) .x18 index moveRegister
  have move : Fetched base s [(atOffset base off, none, none)] moved := by
    let i : Fin 33 := if probe then 8 else 0
    have step := scalar_equal mapping base index 0 s i
    cases probe <;>
      simp only [i, Bool.false_eq_true, if_true, if_false, scalarSite, BitVec.add_assoc] at step <;>
      obtain ⟨_, fetched, rfl⟩ :=
        step atPC moveSource rfl moveGrant.aligned moveGrant.compressed moveGrant.fetched <;>
      exact fetched
  have movedPC : moved.regs.get? .PC = some (atOffset base (off + 2)) := read_put _ _ _
  have movedSP : moved.regs.get? .x2 = some sp := by
    simp (disch := decide) only [moved, lookupMoved, registerAt, setPC, stageAt, read_put_other, atSP]
  have spillRegister : (stageAt moved base (off + 4)).regs.get? .x11 = some index := by
    simp (disch := decide) only [moved, lookupMoved, registerAt, setPC, stageAt,
      read_put_other, read_put]
  have spillSource : (rX_bits (.Regidx 11)).run (stageAt moved base (off + 4)) =
      .ok index (stageAt moved base (off + 4)) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read (stageAt moved base (off + 4)) .x11 index spillRegister
  have spill : Fetched base moved [(atOffset base (off + 2), none, some (sp + 48, 8))] stored := by
    let i : Fin 4 := if probe then 1 else 0
    have step := scratch_store_equal mapping base sp index physical moved i
    cases probe <;>
      simp only [i, Bool.false_eq_true, if_true, if_false] at step <;>
      obtain ⟨_, fetched, rfl⟩ := step movedPC movedSP spillSource storeGrant.aligned
        storeGrant.compressed storeGrant.fetched ram alignment <;>
      exact fetched
  have storedPC : stored.regs.get? .PC = some (atOffset base (off + 4)) := read_put _ _ _
  have storedSP : stored.regs.get? .x2 = some sp := by
    simp (disch := decide) only [stored, lookupSaved, setPC, stageAt, read_put_other, wordRegs]
    exact movedSP
  have inputPtr : Fetched base stored [(atOffset base (off + 4), none, none)] input := by
    let i : Fin 4 := if probe then 2 else 0
    have step := lookup_pointers_equal mapping base sp stored i
    cases probe <;>
      simp only [i, Bool.false_eq_true, if_true, if_false] at step <;>
      obtain ⟨_, fetched, rfl⟩ := step storedPC storedSP inputGrant.aligned
        inputGrant.compressed inputGrant.fetched <;>
      exact fetched
  have inputPC : input.regs.get? .PC = some (atOffset base (off + 6)) := read_put _ _ _
  have inputSP : input.regs.get? .x2 = some sp := by
    simp (disch := decide) only [input, lookupInput, registerAt, setPC, stageAt, read_put_other]
    exact storedSP
  have outputPtr : Fetched base input [(atOffset base (off + 6), none, none)] prepared := by
    let i : Fin 4 := if probe then 3 else 1
    have step := lookup_pointers_equal mapping base sp input i
    cases probe <;>
      simp only [i, Bool.false_eq_true, if_true, if_false] at step <;>
      obtain ⟨_, fetched, rfl⟩ := step inputPC inputSP outputGrant.aligned
        outputGrant.compressed outputGrant.fetched <;>
      exact fetched
  refine ⟨move.append (spill.append (inputPtr.append outputPtr)), read_put _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  all_goals
    simp (disch := decide) only [prepared, lookupPrepared, input, lookupInput, stored, lookupSaved,
      moved, lookupMoved, registerAt, setPC, stageAt, read_put_other, read_put, wordRegs, atSP, atIndex]

end Quic.SetLossTimer.RFC9002.RISCV64
