import Expected.QuicTPIntRISCV64WriterSetup
import Proofs.QuicTPIntRISCV64Setup
import Proofs.QuicCloseTimerRISCV64Prefix

noncomputable section
namespace Quic.TPInt.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs)

set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private def coreIndex (stage : Fin 3) (i : Fin 7) : Nat := 23 + 32 * (Fin.val stage) + Fin.val i

private theorem coreBound (stage : Fin 3) (i : Fin 7) : coreIndex stage i < sites.length := by
  change coreIndex stage i < 158
  have hs := stage.isLt
  have hi := i.isLt
  unfold coreIndex
  omega

private abbrev coreSite (stage : Fin 3) (i : Fin 7) := sites[coreIndex stage i]'(coreBound stage i)

private def coreDecoded (i : Fin 7) : instruction :=
  ([.C_SDSP (18,.Regidx 11), .C_LI (8,.Regidx 12), .C_SDSP (19,.Regidx 12), .C_SDSP (22,.Regidx 10),
    .C_ADDI4SPN (.Cregidx 2,36), .C_ADDI4SPN (.Cregidx 3,38), .C_ADDI4SPN (.Cregidx 4,40)] : List instruction)[i.val]

private theorem coreOffsets (stage : Fin 3) (i : Fin 7) :
    (coreSite stage i).offset = writerOffset stage+2 * (Fin.val i) ∧
    isRVC (halfword (writerOffset stage+2 * (Fin.val i))) = true := by
  have all : ∀ stage : Fin 3, ∀ i : Fin 7,
      (coreSite stage i).offset = writerOffset stage+2 * (Fin.val i) ∧
      isRVC (halfword (writerOffset stage+2 * (Fin.val i))) = true := by decide +kernel
  exact all stage i

private theorem coreDecodes (stage : Fin 3) (i : Fin 7) : (coreSite stage i).decoded = coreDecoded i := by
  rcases stage with ⟨n,bound⟩
  rcases i with ⟨i,ib⟩
  have ns : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  have inds : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases ns with h|h|h <;> subst n <;> rcases inds with h|h|h|h|h|h|h <;> subst i <;> rfl

private theorem writerAdvance (base : Address) (stage : Fin 3) (i : Nat) :
    writerPC base stage i+2 = writerPC base stage (i+1) := by
  simp only [writerPC,linkedAddress]
  change base + BitVec.ofNat 64 (writerOffset stage + Nat.mul 2 i) + BitVec.ofNat 64 2 = _
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  congr 2

private theorem atWriterPC (s : RAMMachine) (base : Address) (stage : Fin 3) (v : WriterSetupData)
    (e : WriterSetupEntry s base stage v) (i : Nat) (h : i < 7) :
    (writerState s base stage v i).regs.get? .PC = some (writerPC base stage i) := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases cases with h|h|h|h|h|h|h <;> subst i
  · exact e.atStart
  all_goals exact read_put _ _ _

private theorem ordinaryStep (s : RAMMachine) (base : Address) (stage : Fin 3) (v : WriterSetupData)
    (e : WriterSetupEntry s base stage v) (i : Fin 7) (after : RAMMachine)
    (target : writerState s base stage v (i.val+1) = writerFinish after base stage i.val)
    (effect : (executeWriterSetup (coreDecoded i)).run (writerBefore (writerState s base stage v i.val) base stage i.val) =
      .ok (.Retire_Success ()) after)
    (next : after.regs.get? .nextPC = some (writerPC base stage (i.val+1))) :
    (retireFetched executeWriterSetup).run (writerState s base stage v i.val) =
      .ok true (writerState s base stage v (i.val+1)) := by
  obtain ⟨even,zca,landing,mapping,granules⟩ := e.fetch i
  obtain ⟨off,kind⟩ := coreOffsets stage i
  have image : InitialFetchGranules mapping (writerState s base stage v i.val) (writerPC base stage i.val)
      (halfword (coreSite stage i).offset) (halfword ((coreSite stage i).offset+2)) := by
    rw [off]; exact granules
  have exactEffect : (executeWriterSetup (coreSite stage i).decoded).run
      (put (writerState s base stage v i.val) .nextPC
        (writerPC base stage i.val + if isRVC (halfword (coreSite stage i).offset) then 2 else 4)) =
      .ok (.Retire_Success ()) after := by
    rw [coreDecodes,off,if_pos kind,writerAdvance]
    exact effect
  rw [target]
  exact retire_mapped executeWriterSetup mapping _ after _ _ _ (List.getElem_mem (coreBound stage i))
    (atWriterPC s base stage v e i.val i.isLt) even zca landing image exactEffect next

private theorem alignedPlus (sp : Address) (a : Nat) (h : sp.toNat % 8 = 0) (n : a % 8 = 0) :
    (sp + BitVec.ofNat 64 a).toNat % 8 = 0 := by
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  omega

private theorem runWriterSetup (s : RAMMachine) (base : Address) (stage : Fin 3) (v : WriterSetupData)
    (e : WriterSetupEntry s base stage v) (i : Fin 7) :
    (retireFetched executeWriterSetup).run (writerState s base stage v i.val) =
      .ok true (writerState s base stage v (i.val+1)) := by
  rcases i with ⟨i,bound⟩
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases cases with h|h|h|h|h|h|h <;> subst i

  · let q := writerBefore (writerState s base stage v 0) base stage 0
    have pointer : q.regs.get? .x2 = some v.sp := by
      simpa (disch := decide) only [q,writerState,writerBefore,writerFinish,wordRegs,read_put_other] using e.sp
    have baseRead : (rX_bits (.Regidx 2)).run q = .ok v.sp q := by
      simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x2 v.sp pointer
    have source : q.regs.get? .x11 = some v.value := by
      simpa (disch := decide) only [q,writerState,writerBefore,writerFinish,wordRegs,read_put_other] using e.val
    have read : (rX_bits (.Regidx 11)).run q = .ok v.value q := by
      simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x11 v.value source
    have stored := run_store_word (.Regidx 11) 144 e.valWrite
      (alignedPlus v.sp 144 e.alignment (by decide)) (.Regidx 2) baseRead rfl read
    exact ordinaryStep s base stage v e 0 (patchWord q v.valuePhysical v.value) rfl stored
      ((congrArg (fun regs => regs.get? .nextPC) (wordRegs q v.valuePhysical v.value)).trans (read_put _ _ _))
  · let q := writerBefore (writerState s base stage v 1) base stage 1
    have constantZero : (rX_bits (.Regidx 0)).run q = .ok 0 q := rfl
    have literal := add_immediate 8 (.Regidx 0) (.Regidx 12) 0 constantZero
      (show (wX_bits (.Regidx 12) (8 : Address)).run q = .ok () (put q .x12 8) from rfl)
    exact ordinaryStep s base stage v e 1 (put q .x12 8) rfl literal
      ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x12)).trans (read_put _ _ _))
  · let q := writerBefore (writerState s base stage v 2) base stage 2
    have pointer : q.regs.get? .x2 = some v.sp := by
      simpa (disch := decide) only [q,writerState,writerBefore,writerFinish,wordRegs,read_put_other] using e.sp
    have baseRead : (rX_bits (.Regidx 2)).run q = .ok v.sp q := by
      simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x2 v.sp pointer
    have source : q.regs.get? .x12 = some 8 := by
      simp (disch := decide) only [q,writerState,writerBefore,writerFinish,wordRegs,read_put_other,read_put]
    have read : (rX_bits (.Regidx 12)).run q = .ok 8 q := by
      simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x12 8 source
    have stored := run_store_word (.Regidx 12) 152 e.capWrite
      (alignedPlus v.sp 152 e.alignment (by decide)) (.Regidx 2) baseRead rfl read
    exact ordinaryStep s base stage v e 2 (patchWord q v.capacityPhysical 8) rfl stored
      ((congrArg (fun regs => regs.get? .nextPC) (wordRegs q v.capacityPhysical 8)).trans (read_put _ _ _))
  · let q := writerBefore (writerState s base stage v 3) base stage 3
    have pointer : q.regs.get? .x2 = some v.sp := by
      simpa (disch := decide) only [q,writerState,writerBefore,writerFinish,wordRegs,read_put_other] using e.sp
    have baseRead : (rX_bits (.Regidx 2)).run q = .ok v.sp q := by
      simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x2 v.sp pointer
    have source : q.regs.get? .x10 = some v.cursor := by
      simpa (disch := decide) only [q,writerState,writerBefore,writerFinish,wordRegs,read_put_other] using e.dst
    have read : (rX_bits (.Regidx 10)).run q = .ok v.cursor q := by
      simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x10 v.cursor source
    have stored := run_store_word (.Regidx 10) 176 e.dstWrite
      (alignedPlus v.sp 176 e.alignment (by decide)) (.Regidx 2) baseRead rfl read
    exact ordinaryStep s base stage v e 3 (patchWord q v.cursorPhysical v.cursor) rfl stored
      ((congrArg (fun regs => regs.get? .nextPC) (wordRegs q v.cursorPhysical v.cursor)).trans (read_put _ _ _))
  · let q := writerBefore (writerState s base stage v 4) base stage 4
    have src : q.regs.get? .x2 = some v.sp := by
      simpa (disch := decide) only [q,writerState,writerBefore,writerFinish,wordRegs,read_put_other] using e.sp
    have read : (rX_bits (.Regidx 2)).run q = .ok v.sp q := by
      simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x2 v.sp src
    have pointer := add_immediate 144 (.Regidx 2) (.Regidx 10) v.sp read
      (show (wX_bits (.Regidx 10) (v.sp+144)).run q = .ok () (put q .x10 (v.sp+144)) from rfl)
    exact ordinaryStep s base stage v e 4 (put q .x10 (v.sp+144)) rfl pointer
      ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x10)).trans (read_put _ _ _))
  · let q := writerBefore (writerState s base stage v 5) base stage 5
    have src : q.regs.get? .x2 = some v.sp := by
      simpa (disch := decide) only [q,writerState,writerBefore,writerFinish,wordRegs,read_put_other] using e.sp
    have read : (rX_bits (.Regidx 2)).run q = .ok v.sp q := by
      simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x2 v.sp src
    have pointer := add_immediate 152 (.Regidx 2) (.Regidx 11) v.sp read
      (show (wX_bits (.Regidx 11) (v.sp+152)).run q = .ok () (put q .x11 (v.sp+152)) from rfl)
    exact ordinaryStep s base stage v e 5 (put q .x11 (v.sp+152)) rfl pointer
      ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x11)).trans (read_put _ _ _))
  · let q := writerBefore (writerState s base stage v 6) base stage 6
    have src : q.regs.get? .x2 = some v.sp := by
      simpa (disch := decide) only [q,writerState,writerBefore,writerFinish,wordRegs,read_put_other] using e.sp
    have read : (rX_bits (.Regidx 2)).run q = .ok v.sp q := by
      simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x2 v.sp src
    have pointer := add_immediate 160 (.Regidx 2) (.Regidx 12) v.sp read
      (show (wX_bits (.Regidx 12) (v.sp+160)).run q = .ok () (put q .x12 (v.sp+160)) from rfl)
    exact ordinaryStep s base stage v e 6 (put q .x12 (v.sp+160)) rfl pointer
      ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x12)).trans (read_put _ _ _))

private theorem callStart (base : Address) (stage : Fin 3) :
    writerPC base stage 7 = callPC base ⟨stage.val+1,by have := stage.isLt; omega⟩ := by
  have all : ∀ i : Fin 3, writerOffset i+2*7 = callOffset ⟨i.val+1,by have := i.isLt; omega⟩ := by
    decide +kernel
  unfold writerPC callPC
  rw [all]

theorem writer_setup_equal : WriterSetupExpected := by
  intro s base stage v e
  dsimp only
  refine ⟨runWriterSetup s base stage v e,?_,?_,?_,?_,?_,?_,rfl⟩
  · rw [← callStart]
    exact read_put _ _ _
  · simp (disch := decide) only [writerState,writerBefore,writerFinish,wordRegs,read_put_other,read_put]
  · simp (disch := decide) only [writerState,writerBefore,writerFinish,wordRegs,read_put_other,read_put]
  · simp (disch := decide) only [writerState,writerBefore,writerFinish,wordRegs,read_put_other,read_put]
  · simpa (disch := decide) only [writerState,writerBefore,writerFinish,wordRegs,read_put_other] using e.sp
  · intro r pc next dst a b
    simp only [writerState,writerBefore,writerFinish,wordRegs,read_put_other _ _ _ _ pc,
      read_put_other _ _ _ _ next,read_put_other _ _ _ _ dst,read_put_other _ _ _ _ a,
      read_put_other _ _ _ _ b]

end Quic.TPInt.RISCV64
