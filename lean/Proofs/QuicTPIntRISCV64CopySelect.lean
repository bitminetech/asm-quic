import Expected.QuicTPIntRISCV64CopySelect
import Proofs.QuicTPIntRISCV64Setup

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.CloseTimer.RISCV64 (add_immediate)

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

private def selectIndex (stage i : Fin 4) := ([36,68,100,124] : List Nat)[stage.val] + Fin.val i

private theorem selectBound (stage i : Fin 4) : selectIndex stage i < sites.length := by
  change selectIndex stage i < 158
  exact (show ∀ a b : Fin 4, selectIndex a b < 158 from by decide +kernel) stage i

private abbrev selectSite (stage i : Fin 4) := sites[selectIndex stage i]'(selectBound stage i)

private def selectInstruction (i : Fin 4) : instruction :=
  ([.RTYPE (.Regidx 11,.Regidx 10,.Regidx 13,.OR),.C_ANDI (7,.Cregidx 5),
    .C_BNEZ (10,.Cregidx 5),.C_LI (8,.Regidx 14)] : List instruction)[i.val]

private theorem selectDecodes (stage i : Fin 4) :
    (selectSite stage i).decoded = selectInstruction i := by
  rcases stage with ⟨a,ha⟩
  rcases i with ⟨b,hb⟩
  have aa : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have bb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases aa with h|h|h|h <;> subst a <;> rcases bb with h|h|h|h <;> subst b <;> rfl

private theorem selectStep (s after : RAMMachine) (base : Address) (stage : Fin 4) (p : CopyPointers)
    (e : CopySelectEntry s base stage p) (i : Fin 4) (live : i.val = 3 → copyMask p = 0) (dest : Address)
    (pc : (selectState s base stage p i.val).regs.get? .PC = some (selectPC base stage i.val))
    (out : selectState s base stage p (i.val+1) = put after .PC dest)
    (effect : (executeCopySelect (selectInstruction i)).run
        (selectBefore (selectState s base stage p i.val) base stage i.val) = .ok (.Retire_Success ()) after)
    (next : after.regs.get? .nextPC = some dest) :
    (retireFetched executeCopySelect).run (selectState s base stage p i.val) =
      .ok true (selectState s base stage p (i.val+1)) := by
  obtain ⟨even,zca,landing,mapping,image⟩ := e.fetch i live
  have off : (selectSite stage i).offset = selectOffset stage i.val :=
    (show ∀ a k : Fin 4, (selectSite a k).offset = selectOffset a k.val from by decide +kernel) stage i
  have grant : InitialFetchGranules mapping (selectState s base stage p i.val) (selectPC base stage i.val)
      (halfword (selectSite stage i).offset) (halfword ((selectSite stage i).offset+2)) := by
    rw [off]
    exact image
  have advance : selectPC base stage i.val + (if isRVC (halfword (selectSite stage i).offset) then 2 else 4) =
      selectPC base stage (i.val+1) := by
    unfold selectPC linkedAddress
    rw [BitVec.add_assoc]
    apply congrArg (fun d : Address => base+d)
    exact (show ∀ a j : Fin 4, BitVec.ofNat 64 (selectOffset a j.val) +
      (if isRVC (halfword (selectSite a j).offset) then (2 : Address) else 4) =
        BitVec.ofNat 64 (selectOffset a (j.val+1)) from by decide +kernel) stage i
  have exec : (executeCopySelect (selectSite stage i).decoded).run
      (put (selectState s base stage p i.val) .nextPC
        (selectPC base stage i.val + if isRVC (halfword (selectSite stage i).offset) then 2 else 4)) =
      .ok (.Retire_Success ()) after := by
    rw [advance,selectDecodes]
    exact effect
  rw [out]
  exact retire_mapped executeCopySelect mapping _ after _ dest _ (List.getElem_mem (selectBound stage i))
    pc even zca landing grant exec next

private theorem selectTarget (base : Address) (stage : Fin 4) :
    selectPC base stage 2 + sign_extend (m := 64) (20 : BitVec 13) = bytePC base stage 0 := by
  unfold selectPC bytePC linkedAddress
  rw [BitVec.add_assoc]
  apply congrArg (fun d : Address => base+d)
  exact (show ∀ j : Fin 4, BitVec.ofNat 64 (selectOffset j 2) +
    sign_extend (m := 64) (20 : BitVec 13) = BitVec.ofNat 64 (byteOffset j 0) from by decide +kernel) stage

private theorem selectWordPC (base : Address) (stage : Fin 4) :
    selectPC base stage 4 = wordPC base stage 0 := by
  unfold selectPC wordPC linkedAddress
  apply congrArg (fun d : Address => base+d)
  exact (show ∀ j : Fin 4, BitVec.ofNat 64 (selectOffset j 4) =
    BitVec.ofNat 64 (wordOffset j 0) from by decide +kernel) stage

private theorem branchSelect (q : RAMMachine) (base : Address) (stage : Fin 4) (p : CopyPointers)
    (pc : q.regs.get? .PC = some (selectPC base stage 2))
    (mask : q.regs.get? .x13 = some (copyMask p))
    (even : Sail.BitVec.access (bytePC base stage 0) 0 = 0#1)
    (zca : (currentlyEnabled .Ext_Zca).run q = .ok true q) :
    (execute_BTYPE 20 (.Regidx 0) (.Regidx 13) .BNE).run q = .ok (.Retire_Success ())
      (if copyMask p = 0 then q else put q .nextPC (bytePC base stage 0)) := by
  have read : (rX_bits (.Regidx 13)).run q = .ok (copyMask p) q := by
    simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x13 (copyMask p) mask
  simp only [execute_BTYPE,run_bind]
  erw [read]
  change (if !(copyMask p == (0 : Address)) then _ else pure RETIRE_SUCCESS : SailM ExecutionResult).run q = _
  by_cases aligned : copyMask p = 0
  · simp only [aligned,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,if_false,if_true,run_pure]
    rfl
  · have neq : (copyMask p == (0 : Address)) = false := beq_eq_false_iff_ne.mpr aligned
    simp only [neq,Bool.not_false,if_true,if_neg aligned,run_bind,run_read q .PC _ pc]
    change (jump_to (selectPC base stage 2 + sign_extend (m := 64) (20 : BitVec 13))).run q = _
    rw [selectTarget]
    exact permit_jump q _ even zca

theorem copy_select_equal : CopySelectExpected := by
  intro s base stage p e
  dsimp only
  have steps (i : Fin 4) (live : i.val = 3 → copyMask p = 0) :
      (retireFetched executeCopySelect).run (selectState s base stage p i.val) =
      .ok true (selectState s base stage p (i.val+1)) := by
    rcases i with ⟨n,hn⟩
    have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases choices with h|h|h|h <;> subst n
    · let q := selectBefore s base stage 0
      have x10 := (read_put_other s .nextPC .x10 (selectPC base stage 1) (by decide)).trans e.dst
      have x11 := (read_put_other s .nextPC .x11 (selectPC base stage 1) (by decide)).trans e.src
      have r10 : (rX_bits (.Regidx 10)).run q = .ok p.dst q := by
        simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x10 p.dst x10
      have r11 : (rX_bits (.Regidx 11)).run q = .ok p.src q := by
        simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x11 p.src x11
      have effect : (execute_RTYPE (.Regidx 11) (.Regidx 10) (.Regidx 13) .OR).run q =
          .ok (.Retire_Success ()) (put q .x13 (p.dst ||| p.src)) := by
        simp only [execute_RTYPE,run_bind]
        erw [r10]
        dsimp only
        erw [r11]
        rfl
      exact selectStep s (put q .x13 (p.dst ||| p.src)) base stage p e 0 live _ e.pc rfl effect
        ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x13)).trans (read_put _ _ _))
    · let q := selectBefore (selectState s base stage p 1) base stage 1
      have x13 : q.regs.get? .x13 = some (p.dst ||| p.src) := by
        simp (disch := decide) only [q,selectState,selectBefore,selectAfter,read_put_other,read_put]
      have read : (rX_bits (.Regidx 13)).run q = .ok (p.dst ||| p.src) q := by
        simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x13 _ x13
      have effect : (execute_ITYPE 7 (.Regidx 13) (.Regidx 13) .ANDI).run q =
          .ok (.Retire_Success ()) (put q .x13 (copyMask p)) := by
        simp only [execute_ITYPE,run_bind]
        erw [read]
        rfl
      exact selectStep s (put q .x13 (copyMask p)) base stage p e 1 live _ (read_put _ _ _) rfl effect
        ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x13)).trans (read_put _ _ _))
    · let q := selectBefore (selectState s base stage p 2) base stage 2
      have atPC : q.regs.get? .PC = some (selectPC base stage 2) :=
        (read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans (read_put _ _ _)
      have atMask : q.regs.get? .x13 = some (copyMask p) := by
        simp (disch := decide) only [q,selectState,selectBefore,selectAfter,read_put_other,read_put]
      have effect := branchSelect q base stage p atPC atMask e.even e.branchZca
      by_cases aligned : copyMask p = 0
      · rw [if_pos aligned] at effect
        apply selectStep s q base stage p e 2 live (selectPC base stage 3) (read_put _ _ _) _ effect
          (read_put _ _ _)
        simp only [selectState,if_pos aligned,selectAfter,q]
      · rw [if_neg aligned] at effect
        apply selectStep s (put q .nextPC (bytePC base stage 0)) base stage p e 2 live _
          (read_put _ _ _) _ effect (read_put _ _ _)
        simp only [selectState,if_neg aligned,q]
    · have aligned := live rfl
      let q := selectBefore (selectState s base stage p 3) base stage 3
      have zero : (rX_bits (.Regidx 0)).run q = .ok 0 q := rfl
      have pc : (selectState s base stage p 3).regs.get? .PC = some (selectPC base stage 3) := by
        simp only [selectState,if_pos aligned,selectAfter,read_put]
      exact selectStep s (put q .x14 8) base stage p e 3 live _ pc rfl
        (add_immediate 8 (.Regidx 0) (.Regidx 14) 0 zero rfl)
        ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x14)).trans (read_put _ _ _))
  refine ⟨steps,?_,?_,?_,?_⟩
  · by_cases aligned : copyMask p = 0
    · simp only [if_pos aligned,selectState,selectAfter,read_put]
      exact congrArg some (selectWordPC base stage)
    · simp only [if_neg aligned,selectState,read_put]
  · intro aligned
    simp (disch := decide) only [if_pos aligned,selectState,selectAfter,selectBefore,read_put_other,read_put]
  · intro r pc next a b
    by_cases aligned : copyMask p = 0 <;>
      simp only [aligned,if_true,if_false,selectState,selectAfter,selectBefore,
        read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,read_put_other _ _ _ _ a,
        read_put_other _ _ _ _ b]
  · by_cases aligned : copyMask p = 0 <;> simp only [aligned,if_true,if_false,selectState] <;> rfl

end Quic.TPInt.RISCV64
