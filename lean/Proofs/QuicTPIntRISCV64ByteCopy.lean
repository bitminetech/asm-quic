import Expected.QuicTPIntRISCV64ByteCopy
import Proofs.QuicTPIntRISCV64Setup
import Proofs.QuicCloseTimerRISCV64Prefix
import Proofs.QuicVlenRISCV64

noncomputable section
namespace Quic.TPInt.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM
open Quic.CloseTimer.RISCV64 (add_immediate)
open Quic.Vlen.RISCV64 (execute_direct_jump)

set_option maxRecDepth 80000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private def byteIndex (stage : Fin 4) (i : Fin 7) : Nat :=
  ([47,79,111,135] : List Nat)[stage.val] + Fin.val i

private theorem byteIndexBound (stage : Fin 4) (i : Fin 7) : byteIndex stage i < sites.length := by
  change byteIndex stage i < 158
  exact (show ∀ j : Fin 4, ∀ k : Fin 7, byteIndex j k < 158 from by decide +kernel) stage i

private abbrev byteSite (stage : Fin 4) (i : Fin 7) := sites[byteIndex stage i]'(byteIndexBound stage i)

private def byteDecoded (i : Fin 7) : instruction :=
  ([.C_BEQZ (9,.Cregidx 4), .LOAD (0,.Regidx 11,.Regidx 15,true,1), .STORE (0,.Regidx 15,.Regidx 10,1),
    .C_ADDI (1,.Regidx 10), .C_ADDI (1,.Regidx 11), .C_ADDI (-1,.Regidx 12),
    .C_J (-8)] : List instruction)[i.val]

private theorem byteDecodes (stage : Fin 4) (i : Fin 7) : (byteSite stage i).decoded = byteDecoded i := by
  rcases stage with ⟨n,bound⟩
  rcases i with ⟨i,ib⟩
  have ns : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  have inds : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases ns with h|h|h|h <;> subst n <;> rcases inds with h|h|h|h|h|h|h <;> subst i <;> rfl

private theorem siteOffset (stage : Fin 4) (i : Fin 7) : (byteSite stage i).offset = byteOffset stage i.val :=
  (show ∀ j : Fin 4, ∀ k : Fin 7, (byteSite j k).offset = byteOffset j k.val from by decide +kernel) stage i

private theorem nextAt (base : Address) (stage : Fin 4) (i : Fin 7) :
    bytePC base stage i.val + (if isRVC (halfword (byteSite stage i).offset) then 2 else 4) =
      bytePC base stage (i.val+1) := by
  unfold bytePC linkedAddress
  rw [BitVec.add_assoc]
  apply congrArg (fun d : Address => base + d)
  exact (show ∀ j : Fin 4, ∀ k : Fin 7, BitVec.ofNat 64 (byteOffset j k.val) +
      (if isRVC (halfword (byteSite j k).offset) then (2 : Address) else 4) =
        BitVec.ofNat 64 (byteOffset j (k.val+1)) from by decide +kernel) stage i

theorem byteAtPCStep (s : RAMMachine) (base : Address) (stage : Fin 4) (v : ByteCopyData)
    (e : ByteCopyEntry s base stage v) (i : Fin 7) :
    (byteState s base stage v i.val).regs.get? .PC = some (bytePC base stage i.val) := by
  rcases i with ⟨n,lt⟩
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases cases with h|h|h|h|h|h|h <;> subst n
  · exact e.atHead
  all_goals exact read_put _ _ _

private theorem retiredByte (s : RAMMachine) (base : Address) (stage : Fin 4) (v : ByteCopyData)
    (e : ByteCopyEntry s base stage v) (i : Fin 7) (after : RAMMachine) (dest : Address)
    (finish : byteState s base stage v (i.val+1) = put after .PC dest)
    (effect : (executeByteCopy (byteDecoded i)).run (byteBefore (byteState s base stage v i.val) base stage i.val) =
      .ok (.Retire_Success ()) after)
    (atNext : after.regs.get? .nextPC = some dest) :
    (retireFetched executeByteCopy).run (byteState s base stage v i.val) =
      .ok true (byteState s base stage v (i.val+1)) := by
  obtain ⟨even,zca,landing,mapping,image⟩ := e.fetch i
  have grant : InitialFetchGranules mapping (byteState s base stage v i.val) (bytePC base stage i.val)
      (halfword (byteSite stage i).offset) (halfword ((byteSite stage i).offset+2)) := by
    rw [siteOffset]
    exact image
  have exec : (executeByteCopy (byteSite stage i).decoded).run
      (put (byteState s base stage v i.val) .nextPC
        (bytePC base stage i.val + if isRVC (halfword (byteSite stage i).offset) then 2 else 4)) =
      .ok (.Retire_Success ()) after := by
    rw [byteDecodes,nextAt]
    exact effect
  rw [finish]
  exact retire_mapped executeByteCopy mapping _ after _ dest _ (List.getElem_mem (byteIndexBound stage i))
    (byteAtPCStep s base stage v e i) even zca landing grant exec atNext

private theorem skip_zero_test (q : RAMMachine) (n : Address)
    (count : q.regs.get? .x12 = some n) (nonzero : n ≠ 0) :
    (execute_BTYPE 18 (.Regidx 0) (.Regidx 12) .BEQ).run q = .ok (.Retire_Success ()) q := by
  have read : (rX_bits (.Regidx 12)).run q = .ok n q := by
    simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x12 n count
  simp only [execute_BTYPE,run_bind]
  erw [read]
  change (EStateM.run (if n == 0 then _ else pure RETIRE_SUCCESS) q) = _
  have nz : (n == (0 : Address)) ≠ true := fun h => nonzero (eq_of_beq h)
  erw [if_neg nz]
  rfl

private theorem load_octet {q : RAMMachine} (b : BitVec 8)
    (read : (vmem_read (.Regidx 11) 0 1 (.Load .Data) false false false).run q = .ok (.Ok b) q) :
    (execute_LOAD 0 (.Regidx 11) (.Regidx 15) true 1).run q =
      .ok (.Retire_Success ()) (put q .x15 (b.zeroExtend 64)) := by
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run q = .ok () q := rfl
  have imm : sign_extend (m := 64) (0 : BitVec 12) = 0#64 := rfl
  simp only [execute_LOAD,run_bind,width,imm]
  erw [read]
  simp only [run_bind]
  rfl

private theorem store_octet {q : RAMMachine} (dst physical : Address) (b : BitVec 8)
    (ram : OrdinaryByteWrite q dst physical) (atDst : q.regs.get? .x10 = some dst)
    (byteValue : q.regs.get? .x15 = some (b.zeroExtend 64)) :
    (execute_STORE 0 (.Regidx 15) (.Regidx 10) 1).run q =
      .ok (.Retire_Success ()) (patchRAM q physical b) := by
  have ptr : (rX_bits (.Regidx 10)).run q = .ok dst q := by
    simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x10 dst atDst
  have read : (rX_bits (.Regidx 15)).run q = .ok (b.zeroExtend 64) q := by
    simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x15 _ byteValue
  have write := registerByteWrite (off := 0) (.Regidx 10) ptr (by simpa using ram) b
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run q = .ok () q := rfl
  have low : (Sail.BitVec.extractLsb (b.zeroExtend 64) ((Int.ofNat (1 : Nat)) * 8 - 1).toNat 0).setWidth (1 * 8) = b := by
    change ((b.zeroExtend 64).extractLsb' 0 8).setWidth 8 = b
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp [BitVec.zeroExtend]
  simp only [execute_STORE,run_bind,run_pure,width,read]
  erw [low,write]
  rfl

private theorem byteJump (base : Address) (stage : Fin 4) :
    bytePC base stage 6 + sign_extend (m := 64) (-16 : BitVec 21) = bytePC base stage 0 := by
  unfold bytePC linkedAddress
  rw [BitVec.add_assoc]
  apply congrArg (fun d : Address => base+d)
  exact (show ∀ j : Fin 4, BitVec.ofNat 64 (byteOffset j 6) +
    sign_extend (m := 64) (-16 : BitVec 21) = BitVec.ofNat 64 (byteOffset j 0) from by decide +kernel) stage

theorem copy_byte_equal : ByteStepExpected := by
  intro s base stage v e
  dsimp only
  refine ⟨?_,read_put _ _ _,?_,?_,?_,rfl,?_⟩
  · intro i
    rcases i with ⟨i,bound⟩
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases cases with h|h|h|h|h|h|h <;> subst i
    · let q := byteBefore s base stage 0
      have count : q.regs.get? .x12 = some v.count :=
        (read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC)).trans e.countReg
      exact retiredByte s base stage v e 0 q _ rfl (skip_zero_test q v.count count e.nonzero) (read_put _ _ _)
    · let q := byteBefore (byteState s base stage v 1) base stage 1
      exact retiredByte s base stage v e 1 (put q .x15 (v.byte.zeroExtend 64)) _ rfl
        (load_octet v.byte e.read)
        ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x15)).trans (read_put _ _ _))
    · let q := byteBefore (byteState s base stage v 2) base stage 2
      have dst : q.regs.get? .x10 = some v.dst := by
        simpa (disch := decide) only [q,byteState,byteBefore,byteFinish,read_put_other] using e.dstReg
      have byte : q.regs.get? .x15 = some (v.byte.zeroExtend 64) := by
        simp (disch := decide) only [q,byteState,byteBefore,byteFinish,read_put_other,read_put]
      exact retiredByte s base stage v e 2 (patchRAM q v.physical v.byte) _ rfl
        (store_octet v.dst v.physical v.byte e.write dst byte) (read_put _ _ _)
    · let q := byteBefore (byteState s base stage v 3) base stage 3
      have atReg : q.regs.get? .x10 = some v.dst := by
        simpa (disch := decide) only [q,byteState,byteBefore,byteFinish,patchRAM,read_put_other] using e.dstReg
      have read : (rX_bits (.Regidx 10)).run q = .ok v.dst q := by
        simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x10 v.dst atReg
      have added := add_immediate (1) (.Regidx 10) (.Regidx 10) v.dst read
        (show (wX_bits (.Regidx 10) (v.dst+1)).run q = .ok () (put q .x10 (v.dst+1)) from rfl)
      exact retiredByte s base stage v e 3 (put q .x10 (v.dst+1)) _ rfl added
        ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x10)).trans (read_put _ _ _))
    · let q := byteBefore (byteState s base stage v 4) base stage 4
      have atReg : q.regs.get? .x11 = some v.src := by
        simpa (disch := decide) only [q,byteState,byteBefore,byteFinish,patchRAM,read_put_other] using e.srcReg
      have read : (rX_bits (.Regidx 11)).run q = .ok v.src q := by
        simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x11 v.src atReg
      have added := add_immediate (1) (.Regidx 11) (.Regidx 11) v.src read
        (show (wX_bits (.Regidx 11) (v.src+1)).run q = .ok () (put q .x11 (v.src+1)) from rfl)
      exact retiredByte s base stage v e 4 (put q .x11 (v.src+1)) _ rfl added
        ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x11)).trans (read_put _ _ _))
    · let q := byteBefore (byteState s base stage v 5) base stage 5
      have atReg : q.regs.get? .x12 = some v.count := by
        simpa (disch := decide) only [q,byteState,byteBefore,byteFinish,patchRAM,read_put_other] using e.countReg
      have read : (rX_bits (.Regidx 12)).run q = .ok v.count q := by
        simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x12 v.count atReg
      have write : (wX_bits (.Regidx 12) (v.count + sign_extend (m := 64) (-1 : BitVec 12))).run q =
          .ok () (put q .x12 (v.count-1)) := by
        rw [show sign_extend (m := 64) (-1 : BitVec 12) = -1 from rfl, ← BitVec.sub_eq_add_neg]
        rfl
      have added := add_immediate (-1) (.Regidx 12) (.Regidx 12) v.count read write
      exact retiredByte s base stage v e 5 (put q .x12 (v.count-1)) _ rfl added
        ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x12)).trans (read_put _ _ _))
    · let q := byteBefore (byteState s base stage v 6) base stage 6
      have atPC : q.regs.get? .PC = some (bytePC base stage 6) :=
        (read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans (byteAtPCStep s base stage v e 6)
      have atNext : q.regs.get? .nextPC = some (bytePC base stage 7) := read_put _ _ _
      have jump := execute_direct_jump q (-16) (bytePC base stage 6) (bytePC base stage 7) atPC atNext e.jumpZca
        (by rw [byteJump]; exact e.headAligned)
      rw [byteJump] at jump
      exact retiredByte s base stage v e 6 (put q .nextPC (bytePC base stage 0)) _ rfl jump (read_put _ _ _)
  · simp (disch := decide) only [byteState,byteBefore,byteFinish,patchRAM,read_put_other,read_put]
  · simp (disch := decide) only [byteState,byteBefore,byteFinish,patchRAM,read_put_other,read_put]
  · simp (disch := decide) only [byteState,byteBefore,byteFinish,patchRAM,read_put_other,read_put]
  · intro r pc next a b c d
    simp only [byteState,byteBefore,byteFinish,patchRAM,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,
      read_put_other _ _ _ _ a,read_put_other _ _ _ _ b,read_put_other _ _ _ _ c,read_put_other _ _ _ _ d]

private theorem byteEnd (base : Address) (stage : Fin 4) :
    bytePC base stage 0 + sign_extend (m := 64) (18 : BitVec 13) = bytePC base stage 7 := by
  unfold bytePC linkedAddress
  rw [BitVec.add_assoc]
  apply congrArg (fun d : Address => base+d)
  exact (show ∀ j : Fin 4, BitVec.ofNat 64 (byteOffset j 0) +
    sign_extend (m := 64) (18 : BitVec 13) = BitVec.ofNat 64 (byteOffset j 7) from by decide +kernel) stage

theorem copy_byte_exit_equal : ByteExitExpected := by
  intro s base stage e
  let q := byteBefore s base stage 0
  let target := bytePC base stage 7
  let end' := put q .nextPC target
  have readCount : (rX_bits (.Regidx 12)).run q = .ok 0 q := by
    have h := (read_put_other s .nextPC .x12 (bytePC base stage 1) (by decide)).trans e.count
    simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x12 0 h
  have readPC : (readReg .PC).run q = .ok (bytePC base stage 0) q :=
    run_read q .PC _ ((read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans e.pc)
  have moved : (jump_to target).run q = .ok (.Retire_Success ()) end' :=
    permit_jump q target e.targetEven e.jumpZca
  have branch : (executeByteCopy (byteDecoded 0)).run q = .ok (.Retire_Success ()) end' := by
    change (execute_BTYPE 18 (.Regidx 0) (.Regidx 12) .BEQ).run q = _
    simp only [execute_BTYPE,run_bind]
    erw [readCount]
    change (do
      let p ← readReg .PC
      jump_to (p+sign_extend (m := 64) (18 : BitVec 13))).run q = _
    rw [run_bind,readPC]
    change (jump_to (bytePC base stage 0 + sign_extend (m := 64) (18 : BitVec 13))).run q = _
    rw [byteEnd]
    exact moved
  obtain ⟨mapping,image⟩ := e.fetch
  have grant : InitialFetchGranules mapping s (bytePC base stage 0)
      (halfword (byteSite stage 0).offset) (halfword ((byteSite stage 0).offset+2)) := by
    rw [siteOffset]
    exact image
  have exec : (executeByteCopy (byteSite stage 0).decoded).run
      (put s .nextPC (bytePC base stage 0 + if isRVC (halfword (byteSite stage 0).offset) then 2 else 4)) =
      .ok (.Retire_Success ()) end' := by
    have next : bytePC base stage 0 +
        (if isRVC (halfword (byteSite stage 0).offset) then 2 else 4) = bytePC base stage 1 :=
      nextAt base stage 0
    rw [byteDecodes,next]
    exact branch
  have retired := retire_mapped executeByteCopy mapping s end' _ target _ (List.getElem_mem (byteIndexBound stage 0))
    e.pc e.even e.zca e.landing grant exec (read_put q .nextPC target)
  exact retired

end Quic.TPInt.RISCV64
