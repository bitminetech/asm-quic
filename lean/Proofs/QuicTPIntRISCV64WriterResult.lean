import Expected.QuicTPIntRISCV64WriterResult
import Proofs.QuicTPIntRISCV64Setup

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM
open Quic.CloseTimer.RISCV64 (add_immediate)

set_option maxRecDepth 1000000
set_option maxHeartbeats 1500000

private def resultIndex (stage : Fin 3) (i : Fin 4) : Nat :=
  31+32*stage.val + ([0,2,3,4] : List Nat)[i.val]

private theorem resultBound (stage : Fin 3) (i : Fin 4) : resultIndex stage i < sites.length := by
  change resultIndex stage i < 158
  exact (show ∀ a : Fin 3, ∀ b : Fin 4, resultIndex a b < 158 from by decide +kernel) stage i

private abbrev resultSite (stage : Fin 3) (i : Fin 4) := sites[resultIndex stage i]'(resultBound stage i)

private def resultInstruction (i : Fin 4) : instruction :=
  ([.C_BEQZ (2,.Cregidx 2),.C_LDSP (22,.Regidx 10),.C_ADDI4SPN (.Cregidx 3,42),
    .C_LDSP (20,.Regidx 12)] : List instruction)[i.val]

private theorem resultDecodes (stage : Fin 3) (i : Fin 4) :
    (resultSite stage i).decoded = resultInstruction i := by
  rcases stage with ⟨a,ha⟩
  rcases i with ⟨b,hb⟩
  have aa : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have bb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases aa with h|h|h <;> subst a <;> rcases bb with h|h|h|h <;> subst b <;> rfl

private theorem resultStep (s after : RAMMachine) (base : Address) (stage : Fin 3) (i : Fin 4)
    (staged dest : Address)
    (e : PublishFetch s base (writerResultOffset stage i.val))
    (advance : writerResultPC base stage i.val+2 = staged)
    (step : (executeWriterResult (resultInstruction i)).run (put s .nextPC staged) =
      .ok (.Retire_Success ()) after)
    (next : after.regs.get? .nextPC = some dest) :
    (retireFetched executeWriterResult).run s = .ok true (put after .PC dest) := by
  obtain ⟨mapping,image⟩ := e.image
  have ⟨off,compressed⟩ := (show ∀ j : Fin 3, ∀ k : Fin 4,
    (resultSite j k).offset = writerResultOffset j k.val ∧
    isRVC (halfword (resultSite j k).offset) = true from by decide +kernel) stage i
  have grant : InitialFetchGranules mapping s (writerResultPC base stage i.val)
      (halfword (resultSite stage i).offset) (halfword ((resultSite stage i).offset+2)) := by
    rw [off]
    exact image
  have execute : (executeWriterResult (resultSite stage i).decoded).run
      (put s .nextPC (writerResultPC base stage i.val +
        if isRVC (halfword (resultSite stage i).offset) then 2 else 4)) = .ok (.Retire_Success ()) after := by
    rw [resultDecodes,if_pos compressed,advance]
    exact step
  exact retire_mapped executeWriterResult mapping s after _ dest _ (List.getElem_mem (resultBound stage i))
    e.pc e.even e.zca e.landing grant execute next

private theorem nextResult (base : Address) (stage : Fin 3) (i : Fin 3) :
    writerResultPC base stage (i.val+1)+2 = writerResultPC base stage (i.val+2) := by
  unfold writerResultPC linkedAddress
  rw [BitVec.add_assoc]
  apply congrArg (fun d : Address => base+d)
  exact (show ∀ a b : Fin 3, BitVec.ofNat 64 (writerResultOffset a (b.val+1)) + 2 =
    BitVec.ofNat 64 (writerResultOffset a (b.val+2)) from by decide +kernel) stage i

private theorem resultGate (s : RAMMachine) (base : Address) (stage : Fin 3) (v : WriterResultData)
    (e : WriterResultEntry s base stage v) :
    (retireFetched executeWriterResult).run s = .ok true (writerResultState s base stage v 1) := by
  let q := put s .nextPC (writerResultPC base stage 0+2)
  have status := (read_put_other s .nextPC .x10 (writerResultPC base stage 0+2) (by decide)).trans e.status
  have zero : (rX_bits (.Regidx 10)).run q = .ok 0 q := by
    simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x10 0 status
  have pc : q.regs.get? .PC = some (writerResultPC base stage 0) :=
    (read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans (e.fetch 0).pc
  let dest := writerResultPC base stage 1
  have target : writerResultPC base stage 0 + sign_extend (m := 64) (4 : BitVec 13) = dest := by
    unfold writerResultPC linkedAddress dest
    rw [BitVec.add_assoc]
    apply congrArg (fun d : Address => base+d)
    exact (show ∀ a : Fin 3, BitVec.ofNat 64 (writerResultOffset a 0) +
      sign_extend (m := 64) (4 : BitVec 13) = BitVec.ofNat 64 (writerResultOffset a 1) from by decide +kernel) stage
  have effect : (execute_BTYPE 4 (.Regidx 0) (.Regidx 10) .BEQ).run q =
      .ok (.Retire_Success ()) (put q .nextPC dest) := by
    simp only [execute_BTYPE,run_bind]
    erw [zero]
    change (do let p ← readReg .PC; jump_to (p+sign_extend (m := 64) (4 : BitVec 13))).run q = _
    rw [run_bind,run_read q .PC _ pc]
    change (jump_to (writerResultPC base stage 0+sign_extend (m := 64) (4 : BitVec 13))).run q = _
    rw [target]
    exact permit_jump q _ e.targetEven e.branchZca
  exact resultStep s (put q .nextPC dest) base stage 0 _ dest (e.fetch 0) rfl effect (read_put _ _ _)

private theorem loadLocal {q t : RAMMachine} (imm : BitVec 12) (dst : regidx) (v : Address)
    (read : (vmem_read (.Regidx 2) (sign_extend (m := 64) imm) 8 (.Load .Data) false false false).run q =
      .ok (.Ok v) q)
    (write : (wX_bits dst v).run q = .ok () t) :
    (execute_LOAD imm (.Regidx 2) dst false 8).run q = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run q = .ok () q := rfl
  simp only [execute_LOAD,run_bind,width]
  erw [read]
  simp only [run_bind]
  erw [show extend_value false v = v from BitVec.signExtend_eq v,write]
  rfl

theorem writer_result_equal : WriterResultExpected := by
  intro s base stage v e
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,rfl,?_⟩
  · intro i
    rcases i with ⟨n,hn⟩
    have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases choices with h|h|h|h <;> subst n
    · exact resultGate s base stage v e
    · let q := writerResultBefore (writerResultState s base stage v 1) base stage 1
      exact resultStep _ (put q .x10 v.cursor) base stage 1 _ _ (e.fetch 1) (nextResult base stage 0)
        (loadLocal 176 (.Regidx 10) v.cursor e.readCursor rfl)
        ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x10)).trans (read_put _ _ _))
    · let q := writerResultBefore (writerResultState s base stage v 2) base stage 2
      have sp : q.regs.get? .x2 = some v.sp := by
        simpa (disch := decide) only [q,writerResultBefore,writerResultState,read_put_other] using e.sp
      have read : (rX_bits (.Regidx 2)).run q = .ok v.sp q := by
        simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x2 v.sp sp
      exact resultStep _ (put q .x11 (v.sp+168)) base stage 2 _ _ (e.fetch 2) (nextResult base stage 1)
        (add_immediate 168 (.Regidx 2) (.Regidx 11) v.sp read rfl)
        ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x11)).trans (read_put _ _ _))
    · let q := writerResultBefore (writerResultState s base stage v 3) base stage 3
      exact resultStep _ (put q .x12 v.size) base stage 3 _ _ (e.fetch 3) (nextResult base stage 2)
        (loadLocal 160 (.Regidx 12) v.size e.readSize rfl)
        ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x12)).trans (read_put _ _ _))
  · have eq : ∀ i : Fin 3, writerResultOffset i 4 = selectOffset (writerResultStage i) 0 := by decide +kernel
    exact (read_put _ _ _).trans (congrArg (fun n => some (linkedAddress base n)) (eq stage))
  · simp (disch := decide) only [writerResultState,writerResultBefore,read_put_other,read_put]
  · simp (disch := decide) only [writerResultState,writerResultBefore,read_put_other,read_put]
  · simp (disch := decide) only [writerResultState,writerResultBefore,read_put_other,read_put]
  · intro r pc next a b c
    simp only [writerResultState,writerResultBefore,read_put_other _ _ _ _ pc,
      read_put_other _ _ _ _ next,read_put_other _ _ _ _ a,read_put_other _ _ _ _ b,read_put_other _ _ _ _ c]

end Quic.TPInt.RISCV64
