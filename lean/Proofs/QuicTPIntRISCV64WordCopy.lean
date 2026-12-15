import Expected.QuicTPIntRISCV64WordCopy
import Proofs.QuicTPIntRISCV64Setup
import Proofs.QuicCloseTimerRISCV64Prefix
import Proofs.QuicVlenRISCV64

noncomputable section
namespace Quic.TPInt.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs)
open Quic.Vlen.RISCV64 (execute_direct_jump)

set_option maxRecDepth 80000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private def wordIndex (stage : Fin 4) (i : Fin 7) : Nat :=
  ([40,72,104,128] : List Nat)[stage.val] + Fin.val i

private theorem wordIndexBound (stage : Fin 4) (i : Fin 7) : wordIndex stage i < sites.length := by
  change wordIndex stage i < 158
  exact (show ∀ j : Fin 4, ∀ k : Fin 7, wordIndex j k < 158 from by decide +kernel) stage i

private abbrev wordSite (stage : Fin 4) (i : Fin 7) := sites[wordIndex stage i]'(wordIndexBound stage i)

private def wordDecoded (i : Fin 7) : instruction :=
  ([.BTYPE (16,.Regidx 14,.Regidx 12,.BLTU), .C_LD (0,.Cregidx 3,.Cregidx 7),
    .C_SD (0,.Cregidx 2,.Cregidx 7), .C_ADDI (8,.Regidx 10), .C_ADDI (8,.Regidx 11),
    .C_ADDI (-8,.Regidx 12), .C_J (-7)] : List instruction)[i.val]

private theorem wordDecodes (stage : Fin 4) (i : Fin 7) : (wordSite stage i).decoded = wordDecoded i := by
  rcases stage with ⟨n,bound⟩
  rcases i with ⟨i,ib⟩
  have ns : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  have inds : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases ns with h|h|h|h <;> subst n <;> rcases inds with h|h|h|h|h|h|h <;> subst i <;> rfl

private theorem siteOffset (stage : Fin 4) (i : Fin 7) : (wordSite stage i).offset = wordOffset stage i.val :=
  (show ∀ j : Fin 4, ∀ k : Fin 7, (wordSite j k).offset = wordOffset j k.val from by decide +kernel) stage i

private theorem nextAt (base : Address) (stage : Fin 4) (i : Fin 7) :
    wordPC base stage i.val + (if isRVC (halfword (wordSite stage i).offset) then 2 else 4) =
      wordPC base stage (i.val+1) := by
  unfold wordPC linkedAddress
  rw [BitVec.add_assoc]
  apply congrArg (fun d : Address => base + d)
  exact (show ∀ j : Fin 4, ∀ k : Fin 7, BitVec.ofNat 64 (wordOffset j k.val) +
      (if isRVC (halfword (wordSite j k).offset) then (2 : Address) else 4) =
        BitVec.ofNat 64 (wordOffset j (k.val+1)) from by decide +kernel) stage i

theorem wordAtPCStep (s : RAMMachine) (base : Address) (stage : Fin 4) (v : WordCopyData)
    (e : WordCopyEntry s base stage v) (i : Fin 7) :
    (wordState s base stage v i.val).regs.get? .PC = some (wordPC base stage i.val) := by
  rcases i with ⟨n,lt⟩
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases cases with h|h|h|h|h|h|h <;> subst n
  · exact e.atHead
  all_goals exact read_put _ _ _

private theorem retiredWord (s : RAMMachine) (base : Address) (stage : Fin 4) (v : WordCopyData)
    (e : WordCopyEntry s base stage v) (i : Fin 7) (after : RAMMachine) (dest : Address)
    (finish : wordState s base stage v (i.val+1) = put after .PC dest)
    (effect : (executeWordCopy (wordDecoded i)).run (wordBefore (wordState s base stage v i.val) base stage i.val) =
      .ok (.Retire_Success ()) after)
    (atNext : after.regs.get? .nextPC = some dest) :
    (retireFetched executeWordCopy).run (wordState s base stage v i.val) =
      .ok true (wordState s base stage v (i.val+1)) := by
  obtain ⟨even,zca,landing,mapping,image⟩ := e.fetch i
  have grant : InitialFetchGranules mapping (wordState s base stage v i.val) (wordPC base stage i.val)
      (halfword (wordSite stage i).offset) (halfword ((wordSite stage i).offset+2)) := by
    rw [siteOffset]
    exact image
  have exec : (executeWordCopy (wordSite stage i).decoded).run
      (put (wordState s base stage v i.val) .nextPC
        (wordPC base stage i.val + if isRVC (halfword (wordSite stage i).offset) then 2 else 4)) =
      .ok (.Retire_Success ()) after := by
    rw [wordDecodes,nextAt]
    exact effect
  rw [finish]
  exact retire_mapped executeWordCopy mapping _ after _ dest _ (List.getElem_mem (wordIndexBound stage i))
    (wordAtPCStep s base stage v e i) even zca landing grant exec atNext

private theorem keep_at_least_word (q : RAMMachine) (n : Address)
    (count : q.regs.get? .x12 = some n) (limit : q.regs.get? .x14 = some 8)
    (enough : 8 ≤ n.toNat) :
    (execute_BTYPE 16 (.Regidx 14) (.Regidx 12) .BLTU).run q = .ok (.Retire_Success ()) q := by
  have read : (rX_bits (.Regidx 12)).run q = .ok n q := by
    simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x12 n count
  have readLimit : (rX_bits (.Regidx 14)).run q = .ok 8 q := by
    simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x14 8 limit
  simp only [execute_BTYPE,run_bind]
  erw [read]
  simp only [run_bind]
  erw [readLimit]
  have guard : zopz0zI_u n 8#64 ≠ true := by
    unfold zopz0zI_u Sail.BitVec.toNatInt
    simp
    omega
  simp only [run_pure]
  erw [if_neg guard]
  rfl

private theorem store_copy_word {q : RAMMachine} (dst physical : Address) (w : BitVec 64)
    (ram : OrdinaryWordWrite q dst physical) (aligned : dst.toNat % 8 = 0) (atDst : q.regs.get? .x10 = some dst)
    (wordValue : q.regs.get? .x15 = some w) :
    (execute_STORE 0 (.Regidx 15) (.Regidx 10) 8).run q =
      .ok (.Retire_Success ()) (patchWord q physical w) := by
  have ptr : (rX_bits (.Regidx 10)).run q = .ok dst q := by
    simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x10 dst atDst
  have read : (rX_bits (.Regidx 15)).run q = .ok w q := by
    simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x15 _ wordValue
  exact run_store_word (.Regidx 15) 0 ram aligned (.Regidx 10) ptr (BitVec.add_zero _) read

private theorem wordJump (base : Address) (stage : Fin 4) :
    wordPC base stage 6 + sign_extend (m := 64) (-14 : BitVec 21) = wordPC base stage 0 := by
  unfold wordPC linkedAddress
  rw [BitVec.add_assoc]
  apply congrArg (fun d : Address => base+d)
  exact (show ∀ j : Fin 4, BitVec.ofNat 64 (wordOffset j 6) +
    sign_extend (m := 64) (-14 : BitVec 21) = BitVec.ofNat 64 (wordOffset j 0) from by decide +kernel) stage

theorem copy_word_equal : WordStepExpected := by
  intro s base stage v e
  dsimp only
  refine ⟨?_,read_put _ _ _,?_,?_,?_,rfl,?_⟩
  · intro i
    rcases i with ⟨i,bound⟩
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases cases with h|h|h|h|h|h|h <;> subst i
    · let q := wordBefore s base stage 0
      have count : q.regs.get? .x12 = some v.count :=
        (read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC)).trans e.countReg
      have limit : q.regs.get? .x14 = some 8 :=
        (read_put_other _ _ _ _ (by decide : Register.x14 ≠ .nextPC)).trans e.limitReg
      exact retiredWord s base stage v e 0 q _ rfl (keep_at_least_word q v.count count limit e.enough) (read_put _ _ _)
    · let q := wordBefore (wordState s base stage v 1) base stage 1
      exact retiredWord s base stage v e 1 (put q .x15 v.word) _ rfl
        (load_word_into (.Regidx 11) (.Regidx 15) v.word e.read rfl)
        ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x15)).trans (read_put _ _ _))
    · let q := wordBefore (wordState s base stage v 2) base stage 2
      have dst : q.regs.get? .x10 = some v.dst := by
        simpa (disch := decide) only [q,wordState,wordBefore,wordFinish,read_put_other] using e.dstReg
      have word : q.regs.get? .x15 = some v.word := by
        simp (disch := decide) only [q,wordState,wordBefore,wordFinish,read_put_other,read_put]
      exact retiredWord s base stage v e 2 (patchWord q v.physical v.word) _ rfl
        (store_copy_word v.dst v.physical v.word e.write e.dstAligned dst word) (read_put _ _ _)
    · let q := wordBefore (wordState s base stage v 3) base stage 3
      have atReg : q.regs.get? .x10 = some v.dst := by
        simpa (disch := decide) only [q,wordState,wordBefore,wordFinish,wordRegs,read_put_other] using e.dstReg
      have read : (rX_bits (.Regidx 10)).run q = .ok v.dst q := by
        simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x10 v.dst atReg
      have added := add_immediate (8) (.Regidx 10) (.Regidx 10) v.dst read
        (show (wX_bits (.Regidx 10) (v.dst+8)).run q = .ok () (put q .x10 (v.dst+8)) from rfl)
      exact retiredWord s base stage v e 3 (put q .x10 (v.dst+8)) _ rfl added
        ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x10)).trans (read_put _ _ _))
    · let q := wordBefore (wordState s base stage v 4) base stage 4
      have atReg : q.regs.get? .x11 = some v.src := by
        simpa (disch := decide) only [q,wordState,wordBefore,wordFinish,wordRegs,read_put_other] using e.srcReg
      have read : (rX_bits (.Regidx 11)).run q = .ok v.src q := by
        simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x11 v.src atReg
      have added := add_immediate (8) (.Regidx 11) (.Regidx 11) v.src read
        (show (wX_bits (.Regidx 11) (v.src+8)).run q = .ok () (put q .x11 (v.src+8)) from rfl)
      exact retiredWord s base stage v e 4 (put q .x11 (v.src+8)) _ rfl added
        ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x11)).trans (read_put _ _ _))
    · let q := wordBefore (wordState s base stage v 5) base stage 5
      have atReg : q.regs.get? .x12 = some v.count := by
        simpa (disch := decide) only [q,wordState,wordBefore,wordFinish,wordRegs,read_put_other] using e.countReg
      have read : (rX_bits (.Regidx 12)).run q = .ok v.count q := by
        simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x12 v.count atReg
      have write : (wX_bits (.Regidx 12) (v.count + sign_extend (m := 64) (-8 : BitVec 12))).run q =
          .ok () (put q .x12 (v.count-8)) := by
        rw [show sign_extend (m := 64) (-8 : BitVec 12) = -8 from rfl, ← BitVec.sub_eq_add_neg]
        rfl
      have added := add_immediate (-8) (.Regidx 12) (.Regidx 12) v.count read write
      exact retiredWord s base stage v e 5 (put q .x12 (v.count-8)) _ rfl added
        ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x12)).trans (read_put _ _ _))
    · let q := wordBefore (wordState s base stage v 6) base stage 6
      have atPC : q.regs.get? .PC = some (wordPC base stage 6) :=
        (read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans (wordAtPCStep s base stage v e 6)
      have atNext : q.regs.get? .nextPC = some (wordPC base stage 7) := read_put _ _ _
      have jump := execute_direct_jump q (-14) (wordPC base stage 6) (wordPC base stage 7) atPC atNext e.jumpZca
        (by rw [wordJump]; exact e.headAligned)
      rw [wordJump] at jump
      exact retiredWord s base stage v e 6 (put q .nextPC (wordPC base stage 0)) _ rfl jump (read_put _ _ _)
  · simp (disch := decide) only [wordState,wordBefore,wordFinish,wordRegs,read_put_other,read_put]
  · simp (disch := decide) only [wordState,wordBefore,wordFinish,wordRegs,read_put_other,read_put]
  · simp (disch := decide) only [wordState,wordBefore,wordFinish,wordRegs,read_put_other,read_put]
  · intro r pc next a b c d
    simp only [wordState,wordBefore,wordFinish,wordRegs,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,
      read_put_other _ _ _ _ a,read_put_other _ _ _ _ b,read_put_other _ _ _ _ c,read_put_other _ _ _ _ d]

private theorem wordEnd (base : Address) (stage : Fin 4) :
    wordPC base stage 0 + sign_extend (m := 64) (16 : BitVec 13) = wordPC base stage 7 := by
  unfold wordPC linkedAddress
  rw [BitVec.add_assoc]
  apply congrArg (fun d : Address => base+d)
  exact (show ∀ j : Fin 4, BitVec.ofNat 64 (wordOffset j 0) +
    sign_extend (m := 64) (16 : BitVec 13) = BitVec.ofNat 64 (wordOffset j 7) from by decide +kernel) stage

theorem copy_word_exit_equal : WordExitExpected := by
  intro s base stage count e
  let q := wordBefore s base stage 0
  let target := wordPC base stage 7
  let end' := put q .nextPC target
  have readCount : (rX_bits (.Regidx 12)).run q = .ok count q := by
    have h := (read_put_other s .nextPC .x12 (wordPC base stage 1) (by decide)).trans e.countReg
    simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x12 count h
  have readLimit : (rX_bits (.Regidx 14)).run q = .ok 8 q := by
    have h := (read_put_other s .nextPC .x14 (wordPC base stage 1) (by decide)).trans e.limit
    simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x14 8 h
  have take : zopz0zI_u count 8#64 = true := by
    have short := e.short
    unfold zopz0zI_u Sail.BitVec.toNatInt
    simp
    omega
  have readPC : (readReg .PC).run q = .ok (wordPC base stage 0) q :=
    run_read q .PC _ ((read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans e.pc)
  have moved : (jump_to target).run q = .ok (.Retire_Success ()) end' :=
    permit_jump q target e.targetEven e.jumpZca
  have branch : (executeWordCopy (wordDecoded 0)).run q = .ok (.Retire_Success ()) end' := by
    change (execute_BTYPE 16 (.Regidx 14) (.Regidx 12) .BLTU).run q = _
    simp only [execute_BTYPE,run_bind]
    erw [readCount]
    simp only [run_bind]
    erw [readLimit]
    simp only [run_pure]
    erw [if_pos take]
    change (do
      let p ← readReg .PC
      jump_to (p+sign_extend (m := 64) (16 : BitVec 13))).run q = _
    rw [run_bind,readPC]
    change (jump_to (wordPC base stage 0 + sign_extend (m := 64) (16 : BitVec 13))).run q = _
    rw [wordEnd]
    exact moved
  obtain ⟨mapping,image⟩ := e.fetch
  have grant : InitialFetchGranules mapping s (wordPC base stage 0)
      (halfword (wordSite stage 0).offset) (halfword ((wordSite stage 0).offset+2)) := by
    rw [siteOffset]
    exact image
  have exec : (executeWordCopy (wordSite stage 0).decoded).run
      (put s .nextPC (wordPC base stage 0 + if isRVC (halfword (wordSite stage 0).offset) then 2 else 4)) =
      .ok (.Retire_Success ()) end' := by
    have next : wordPC base stage 0 +
        (if isRVC (halfword (wordSite stage 0).offset) then 2 else 4) = wordPC base stage 1 :=
      nextAt base stage 0
    rw [wordDecodes,next]
    exact branch
  have retired := retire_mapped executeWordCopy mapping s end' _ target _ (List.getElem_mem (wordIndexBound stage 0))
    e.pc e.even e.zca e.landing grant exec (read_put q .nextPC target)
  exact retired

end Quic.TPInt.RISCV64

