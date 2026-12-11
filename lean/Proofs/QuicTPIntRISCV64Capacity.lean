import Expected.QuicTPIntRISCV64Capacity
import Proofs.QuicTPIntRISCV64Setup

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.CloseTimer.RISCV64 (add_immediate)

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

private theorem capacityBound (i : Fin 4) : 118 + Fin.val i < sites.length := by
  change 118 + Fin.val i < 158
  have := i.isLt
  omega

private abbrev capacitySite (i : Fin 4) := sites[118 + Fin.val i]'(capacityBound i)

private theorem capacityStep (s after : RAMMachine) (base : Address) (v : CapacityData)
    (e : CapacityEntry s base v) (i : Fin 4) (dest : Address)
    (pc : (capacityState s base v i.val).regs.get? .PC = some (capacityPC base i.val))
    (out : capacityState s base v (i.val+1) = put after .PC dest)
    (effect : (executeCapacity (capacitySite i).decoded).run
        (capacityBefore (capacityState s base v i.val) base i.val) = .ok (.Retire_Success ()) after)
    (next : after.regs.get? .nextPC = some dest) :
    (retireFetched executeCapacity).run (capacityState s base v i.val) =
      .ok true (capacityState s base v (i.val+1)) := by
  obtain ⟨even,zca,landing,mapping,image⟩ := e.fetch i
  have off : (capacitySite i).offset = capacityOffset i.val :=
    (show ∀ k : Fin 4, (capacitySite k).offset = capacityOffset k.val from by decide +kernel) i
  have grant : InitialFetchGranules mapping (capacityState s base v i.val) (capacityPC base i.val)
      (halfword (capacitySite i).offset) (halfword ((capacitySite i).offset+2)) := by
    rw [off]
    exact image
  have advance : capacityPC base i.val + (if isRVC (halfword (capacitySite i).offset) then 2 else 4) =
      capacityPC base (i.val+1) := by
    unfold capacityPC linkedAddress
    rw [BitVec.add_assoc]
    apply congrArg (fun d : Address => base+d)
    exact (show ∀ j : Fin 4, BitVec.ofNat 64 (capacityOffset j.val) +
      (if isRVC (halfword (capacitySite j).offset) then (2 : Address) else 4) =
        BitVec.ofNat 64 (capacityOffset (j.val+1)) from by decide +kernel) i
  have exec : (executeCapacity (capacitySite i).decoded).run
      (put (capacityState s base v i.val) .nextPC
        (capacityPC base i.val + if isRVC (halfword (capacitySite i).offset) then 2 else 4)) =
      .ok (.Retire_Success ()) after := by
    rw [advance]
    exact effect
  rw [out]
  exact retire_mapped executeCapacity mapping _ after _ dest _ (List.getElem_mem (capacityBound i))
    pc even zca landing grant exec next

private theorem read12 (q : RAMMachine) (value : Address) (h : q.regs.get? .x12 = some value) :
    (rX_bits (.Regidx 12)).run q = .ok value q := by
  simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x12 value h

private theorem capacityBranch (q : RAMMachine) (base : Address) (v : CapacityData)
    (pc : q.regs.get? .PC = some (capacityPC base 3))
    (available : q.regs.get? .x19 = some v.available) (size : q.regs.get? .x12 = some (wireSize v))
    (even : Sail.BitVec.access (capacityTarget base v) 0 = 0#1)
    (zca : (currentlyEnabled .Ext_Zca).run q = .ok true q) :
    (execute_BTYPE 58 (.Regidx 12) (.Regidx 19) .BLTU).run q = .ok (.Retire_Success ())
      (if v.available.toNat < (wireSize v).toNat then put q .nextPC (capacityTarget base v) else q) := by
  have lhs : (rX_bits (.Regidx 19)).run q = .ok v.available q := by
    simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x19 v.available available
  have rhs := read12 q (wireSize v) size
  simp only [execute_BTYPE,run_bind]
  erw [lhs]
  simp only [run_bind]
  erw [rhs]
  simp only [run_pure]
  have gate : zopz0zI_u v.available (wireSize v) = true ↔ v.available.toNat < (wireSize v).toNat := by
    simp [zopz0zI_u,Sail.BitVec.toNatInt]
  by_cases short : v.available.toNat < (wireSize v).toNat
  · erw [if_pos (gate.mpr short),if_pos short]
    rw [run_bind,run_read q .PC _ pc]
    change (jump_to (capacityPC base 3 + sign_extend (m := 64) (58 : BitVec 13))).run q = _
    have target : capacityPC base 3 + sign_extend (m := 64) (58 : BitVec 13) = capacityTarget base v := by
      simp only [capacityTarget,if_pos short]
      change base+280+58 = base+338
      bv_omega
    rw [target]
    exact permit_jump q _ even zca
  · erw [if_neg (fun h => short (gate.mp h)),if_neg short]
    rfl

theorem capacity_equal : CapacityExpected := by
  intro s base v e
  dsimp only
  have steps (i : Fin 4) : (retireFetched executeCapacity).run (capacityState s base v i.val) =
      .ok true (capacityState s base v (i.val+1)) := by
    rcases i with ⟨n,hn⟩
    have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases choices with h|h|h|h <;> subst n
    · let q := capacityBefore s base 0
      have sp := (read_put_other s .nextPC .x2 (capacityPC base 1) (by decide)).trans e.sp
      have read : (rX_bits (.Regidx 2)).run q = .ok v.sp q := by
        simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x2 v.sp sp
      exact capacityStep s (put q .x11 (v.sp+112)) base v e 0 _ e.pc rfl
        (add_immediate 112 (.Regidx 2) (.Regidx 11) v.sp read rfl)
        ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x11)).trans (read_put _ _ _))
    · let q := capacityBefore (capacityState s base v 1) base 1
      have x10 : q.regs.get? .x10 = some v.cursor := by
        simpa (disch := decide) only [q,capacityState,capacityBefore,capacityFallthrough,read_put_other]
          using e.cursor
      have x11 : q.regs.get? .x11 = some (v.sp+112) := by
        simp (disch := decide) only [q,capacityState,capacityBefore,capacityFallthrough,read_put_other,read_put]
      have r10 : (rX_bits (.Regidx 10)).run q = .ok v.cursor q := by
        simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x10 v.cursor x10
      have r11 : (rX_bits (.Regidx 11)).run q = .ok (v.sp+112) q := by
        simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x11 (v.sp+112) x11
      have effect : (execute_RTYPE (.Regidx 11) (.Regidx 10) (.Regidx 12) .SUB).run q =
          .ok (.Retire_Success ()) (put q .x12 (wireSize v)) := by
        simp only [execute_RTYPE,run_bind]
        erw [r10]
        dsimp only
        erw [r11]
        rfl
      exact capacityStep s (put q .x12 (wireSize v)) base v e 1 _ (read_put _ _ _) rfl effect
        ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x12)).trans (read_put _ _ _))
    · let q := capacityBefore (capacityState s base v 2) base 2
      have zero : (rX_bits (.Regidx 0)).run q = .ok 0 q := rfl
      exact capacityStep s (put q .x10 1) base v e 2 _ (read_put _ _ _) rfl
        (add_immediate 1 (.Regidx 0) (.Regidx 10) 0 zero rfl)
        ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x10)).trans (read_put _ _ _))
    · let q := capacityBefore (capacityState s base v 3) base 3
      have pc : q.regs.get? .PC = some (capacityPC base 3) :=
        (read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans (read_put _ _ _)
      have avail : q.regs.get? .x19 = some v.available := by
        simpa (disch := decide) only [q,capacityState,capacityBefore,capacityFallthrough,read_put_other]
          using e.available
      have len : q.regs.get? .x12 = some (wireSize v) := by
        simp (disch := decide) only [q,capacityState,capacityBefore,capacityFallthrough,read_put_other,read_put]
      let out := if v.available.toNat < (wireSize v).toNat then put q .nextPC (capacityTarget base v) else q
      have afterPC : out.regs.get? .nextPC = some (capacityTarget base v) := by
        by_cases short : v.available.toNat < (wireSize v).toNat
        · rw [show out = put q .nextPC (capacityTarget base v) by simp only [out,if_pos short]]
          exact read_put _ _ _
        · simp only [out,capacityTarget,if_neg short,q,capacityBefore,read_put]
      exact capacityStep s out base v e 3 _ (read_put _ _ _) rfl
        (capacityBranch q base v pc avail len e.targetEven e.branchZca) afterPC
  refine ⟨steps,read_put _ _ _,?_,?_,?_,?_,?_⟩
  all_goals by_cases short : v.available.toNat < (wireSize v).toNat
  all_goals simp (disch := decide) only [capacityState,capacityFallthrough,capacityBefore,
    short,if_true,if_false,read_put_other,read_put]
  all_goals first | rfl | intro r pc next a b c
  all_goals simp only [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,read_put_other _ _ _ _ a,
    read_put_other _ _ _ _ b,read_put_other _ _ _ _ c]

end Quic.TPInt.RISCV64
