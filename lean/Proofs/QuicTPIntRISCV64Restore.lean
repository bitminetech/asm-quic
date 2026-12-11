import Expected.QuicTPIntRISCV64Restore
import Proofs.QuicTPIntRISCV64Setup
import Proofs.QuicVlenRISCV64

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM
open Quic.CloseTimer.RISCV64 (add_immediate)
open Quic.Vlen.RISCV64 (return_to_link)

set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private theorem restoreSiteBound (n : Fin 15) : 143+n.val < sites.length := by
  change 143+n.val < 158
  exact Nat.add_lt_add_left n.isLt 143

private abbrev restoreSite (n : Fin 15) := sites[143+n.val]'(restoreSiteBound n)

private theorem exactOffset (n : Fin 15) :
    (restoreSite n).offset = restoreOffset n.val ∧ isRVC (halfword (restoreSite n).offset) = true :=
  (show ∀ i : Fin 15, (restoreSite i).offset = restoreOffset i.val ∧
    isRVC (halfword (restoreSite i).offset) = true from by decide +kernel) n

private theorem restoreNext (base : Address) (n : Nat) : restorePC base n+2 = restorePC base (n+1) := by
  unfold restorePC restoreOffset
  change base + BitVec.ofNat 64 (338+2*n) + BitVec.ofNat 64 2 = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2

private theorem restoreStep (s after : RAMMachine) (base : Address) (n : Fin 15) (target : Address)
    (entry : RestoreFetch s base n.val)
    (effect : (executeRestore (restoreSite n).decoded).run (restoreBefore s base n.val) =
      .ok (.Retire_Success ()) after)
    (next : after.regs.get? .nextPC = some target) :
    (retireFetched executeRestore).run s = .ok true (put after .PC target) := by
  obtain ⟨offset,compressed⟩ := exactOffset n
  obtain ⟨mapping,image⟩ := entry.granules
  have grant : InitialFetchGranules mapping s (restorePC base n.val)
      (halfword (restoreSite n).offset) (halfword ((restoreSite n).offset+2)) := by
    rw [offset]
    exact image
  have exec : (executeRestore (restoreSite n).decoded).run
      (put s .nextPC (restorePC base n.val + if isRVC (halfword (restoreSite n).offset) then 2 else 4)) =
      .ok (.Retire_Success ()) after := by
    rw [if_pos compressed,restoreNext]
    exact effect
  exact retire_mapped executeRestore mapping s after _ target _ (List.getElem_mem (restoreSiteBound n))
    entry.atPC entry.even entry.zca entry.landing grant exec next

private theorem loadImmediate {q t : RAMMachine} (imm : BitVec 12) (dst : regidx) (v : Address)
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

private theorem restoreDistinct (slot : Fin 13) :
    restoreRegister slot ≠ .nextPC ∧ restoreRegister slot ≠ .PC ∧ restoreRegister slot ≠ .x2 ∧
    restoreRegister slot ≠ .x10 :=
  (show ∀ i : Fin 13, restoreRegister i ≠ .nextPC ∧ restoreRegister i ≠ .PC ∧
    restoreRegister i ≠ .x2 ∧ restoreRegister i ≠ .x10 from by decide +kernel) slot

private theorem slotsDistinct (i j : Fin 13) (ne : i ≠ j) : restoreRegister i ≠ restoreRegister j :=
  (show ∀ a b : Fin 13, a ≠ b → restoreRegister a ≠ restoreRegister b from by decide +kernel) i j ne

private theorem restoreLoad (s : RAMMachine) (base : Address) (value : Nat → Address) (slot : Fin 13)
    (e : RestoreFetch s base slot.val)
    (read : let q := restoreBefore s base slot.val
      (vmem_read (.Regidx 2) (BitVec.ofNat 64 (8*slot.val)) 8 (.Load .Data) false false false).run q =
          .ok (.Ok (value slot.val)) q) :
    (retireFetched executeRestore).run s =
      .ok true (put (restoreWord s base slot (value slot.val)) .PC (restorePC base (slot.val+1))) := by
  let n : Fin 15 := ⟨slot.val, by omega⟩
  apply restoreStep s _ base n (restorePC base (slot.val+1)) e
  · rcases slot with ⟨i,hi⟩
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
        i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
    rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst i
    all_goals exact loadImmediate _ _ _ read rfl
  · exact (read_put_other _ _ _ _ (Ne.symm (restoreDistinct slot).1)).trans (read_put _ _ _)

private theorem load_kept (s : RAMMachine) (base : Address) (value : Nat → Address) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (n : Nat)
    (kept : ∀ i : Fin 13, i.val < n → r ≠ restoreRegister i) :
    (restoreState s base value n).regs.get? r = s.regs.get? r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [restoreState]
    split
    · rename_i h
      have keepHere : r ≠ restoreRegister ⟨n,h⟩ := kept ⟨n,h⟩ (Nat.lt_succ_self n)
      simp only [restoreWord,restoreBefore,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,
        read_put_other _ _ _ _ keepHere]
      exact ih (fun i hi => kept i (by omega))
    · exact ih (fun i hi => kept i (by omega))

private theorem load_assigned (s : RAMMachine) (base : Address) (value : Nat → Address) (i : Fin 13)
    (n : Nat) (seen : i.val < n) :
    (restoreState s base value n).regs.get? (restoreRegister i) = some (restoreValue i (value i.val)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [restoreState]
    split
    · rename_i h
      let j : Fin 13 := ⟨n,h⟩
      by_cases same : i = j
      · subst i
        exact (read_put_other _ _ _ _ (restoreDistinct j).2.1).trans (read_put _ _ _)
      · have other : restoreRegister i ≠ restoreRegister ⟨n,h⟩ := slotsDistinct i j same
        simp only [restoreWord,restoreBefore,read_put_other _ _ _ _ (restoreDistinct i).2.1,
          read_put_other _ _ _ _ (restoreDistinct i).1,read_put_other _ _ _ _ other]
        exact ih (by
          have ne : i.val ≠ n := fun a => same (Fin.ext a)
          omega)
    · exact ih (by omega)

private theorem load_memory (s : RAMMachine) (base : Address) (value : Nat → Address) (n : Nat) :
    (restoreState s base value n).mem = s.mem := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [restoreState]
    split
    · exact ih
    · exact ih

private theorem put_memory (s : RAMMachine) (r : Register) (v : RegisterType r) :
    (put s r v).mem = s.mem := rfl

theorem restore_equal : RestoreExpected := by
  intro s base sp target value e
  dsimp only
  let q := restoreState s base value 13
  let unstacked := restoredStack q base sp
  have holdsStack : q.regs.get? .x2 = some sp :=
    (load_kept s base value .x2 (by decide) (by decide) 13 (fun i _ => Ne.symm (restoreDistinct i).2.2.1)).trans e.spReg
  let staged := restoreBefore q base 13
  have readStack : (rX_bits (.Regidx 2)).run staged = .ok sp staged := by
    have atReg := (read_put_other q .nextPC .x2 (restorePC base 14) (by decide)).trans holdsStack
    simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read staged .x2 sp atReg
  have unstack : (retireFetched executeRestore).run q = .ok true unstacked :=
    restoreStep q (put staged .x2 (sp+192)) base 13 _ e.deallocate
      (add_immediate 192 (.Regidx 2) (.Regidx 2) sp readStack rfl)
      ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x2)).trans (read_put _ _ _))
  let ret := restoreBefore unstacked base 14
  have loadedLink : q.regs.get? .x1 = some target := by
    have h := load_assigned s base value 0 13 (by decide)
    change q.regs.get? .x1 = some (value 0) at h
    exact h.trans (congrArg some e.targetValue)
  have link : ret.regs.get? .x1 = some target := by
    simpa (disch := decide) only [ret,unstacked,restoredStack,restoreBefore,read_put_other] using loadedLink
  have retStep : (retireFetched executeRestore).run unstacked =
      .ok true (returnedState unstacked base target) :=
    restoreStep unstacked (put ret .nextPC target) base 14 target e.returnFetch
      (return_to_link ret target _ link (read_put _ _ _) e.even e.returnZca e.returnLanding)
      (read_put _ _ _)
  refine ⟨?_,unstack,retStep,read_put (put ret .nextPC target) .PC target,?_,?_,?_,?_⟩
  · intro slot
    rw [restoreState, dif_pos slot.isLt]
    exact restoreLoad _ base value slot (e.fetch slot) (e.read slot)
  · simp (disch := decide) only [returnedState,restoredStack,restoreBefore,read_put_other,read_put]
  · intro i
    have kept := restoreDistinct i
    simpa only [returnedState,restoredStack,restoreBefore,read_put_other _ _ _ _ kept.1,
      read_put_other _ _ _ _ kept.2.1,read_put_other _ _ _ _ kept.2.2.1] using
      load_assigned s base value i 13 i.isLt
  · simpa (disch := decide) only [returnedState,restoredStack,restoreBefore,read_put_other] using
      load_kept s base value .x10 (by decide) (by decide) 13 (fun i _ => Ne.symm (restoreDistinct i).2.2.2)
  · simpa only [returnedState,restoredStack,restoreBefore,put_memory] using load_memory s base value 13

end Quic.TPInt.RISCV64
