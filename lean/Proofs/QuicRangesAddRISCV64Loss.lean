import Proofs.QuicRangesAddRISCV64Merge

noncomputable section

namespace Quic.RangesAdd.RISCV64

open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Obs Chain)

attribute [local irreducible] bytes listBytes

def lossSplice (c : Invocation) (i : Nat) : Splice :=
  ⟨min i 3, 4, hull (incoming c) (row c 3)⟩

def lossDispatchTrace (load : Load .linuxRV) (i : Nat) : List Obs :=
  [siteObs load 110 4, siteObs load 142 2, siteObs load 144 4, siteObs load 148 4] ++
    if i = 4 then [siteObs load 152 2] else []

structure LossRegisters (load : Load .linuxRV) (c : Invocation) (s : RAMMachine)
    (first off : Nat) (interval : Interval) : Prop where
  live : stable c s
  pc : s.regs.get? .PC = some (atOffset load.actualEntry off)
  list : ScratchGPR.get s .a0 = some c.list
  start : ScratchGPR.get s .a1 = some interval.start
  stop : ScratchGPR.get s .a2 = some interval.stop
  firstReg : ScratchGPR.get s .a4 = some (slotPtr c first)
  past : ScratchGPR.get s .a5 = some (slotPtr c 4)
  memory : bytes c s = bytes c c.state

set_option maxHeartbeats 4000000 in
theorem loss_dispatch (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (i : Nat)
    (input : Entered registered load c) (sel : ScanSelected load c s i 110)
    (full : activeCount c = 4) (cap : requestWord c 16 = 4) (bound : i ≤ 4) :
    ∃ t, Chain (transition load) s (lossDispatchTrace load i) t ∧
      LossRegisters load c t (min i 3) 154 (incoming c) := by
  let count := BitVec.ofNat 64 (activeCount c)
  let capWord := requestWord c 16
  let taken := branchCond count capWord .BEQ
  have flag : taken = true := by simp [taken, branchCond, count, full, capWord, cap]
  let u := branchState load s 110 4 142 taken
  have step110 : transition load s (siteObs load 110 4) u :=
    step_branch input.1 input.2 sel.live (by decide +kernel) sel.pc 32 .a3 .a6 count capWord .BEQ
      (by simp) rfl (sel.regs .a3 (by decide)) (sel.regs .a6 (by decide)) (by decide) (by decide)
  have uPc : u.regs.get? .PC = some (atOffset load.actualEntry 142) := by
    have h := branch_pc load s 110 4 142 taken
    rw [show (if taken then 142 else 110+4) = 142 by rw [flag]; rfl] at h
    exact h
  have uLive : stable c u := branch_live (load := load) sel.live 110 4 142 taken
  let v := advance load u 142 2 .a7 4
  have step142 : transition load u (siteObs load 142 2) v :=
    step_addi input.1 input.2 uLive (by decide +kernel) uPc 4 (.Regidx 0) .a7 0 rfl (read_zero _)
  have vLive : stable c v := advance_live uLive 142 2 .a7 4
  have vReg (r : ScratchGPR) (nr : r ≠ .a7) : ScratchGPR.get v r = ScratchGPR.get s r :=
    (advance_other _ _ _ _ _ _ _ nr).trans (branch_reg _ _ _ _ _ _ _)
  let reject := branchCond capWord 4 .BNE
  let w := branchState load v 144 4 242 reject
  have step144 : transition load v (siteObs load 144 4) w :=
    step_branch input.1 input.2 vLive (by decide +kernel) (advance_pc _ _ _ _ _ _)
      98 .a6 .a7 capWord 4 .BNE (by simp) rfl ((vReg .a6 (by decide)).trans (sel.regs .a6 (by decide)))
      (advance_reg _ _ _ _ _ _) (by decide) (by decide)
  have rejectFlag : reject = false := by simp [reject, branchCond, capWord, cap]
  have wPc : w.regs.get? .PC = some (atOffset load.actualEntry 148) := by
    have h := branch_pc load v 144 4 242 reject
    rw [show (if reject then 242 else 144+4) = 148 by rw [rejectFlag]; rfl] at h
    exact h
  have wLive : stable c w := branch_live (load := load) vLive 144 4 242 reject
  have wReg (r : ScratchGPR) (nr : r ≠ .a7) : ScratchGPR.get w r = ScratchGPR.get s r :=
    (branch_reg _ _ _ _ _ _ _).trans (vReg r nr)
  have wPast : ScratchGPR.get w .a5 = some (slotPtr c 4) := by
    rw [← full]
    exact (wReg .a5 (by decide)).trans (sel.regs .a5 (by decide))
  let skip := branchCond (slotPtr c i) (slotPtr c 4) .BNE
  let x := branchState load w 148 4 154 skip
  have step148 : transition load w (siteObs load 148 4) x :=
    step_branch input.1 input.2 wLive (by decide +kernel) wPc 6 .a4 .a5 _ _ .BNE (by simp) rfl
      ((wReg .a4 (by decide)).trans (sel.regs .a4 (by decide))) wPast (by decide) (by decide)
  have xLive : stable c x := branch_live (load := load) wLive 148 4 154 skip
  have xReg (r : ScratchGPR) (nr : r ≠ .a7) : ScratchGPR.get x r = ScratchGPR.get s r :=
    (branch_reg _ _ _ _ _ _ _).trans (wReg r nr)
  have xPast : ScratchGPR.get x .a5 = some (slotPtr c 4) := (branch_reg _ _ _ _ _ _ _).trans wPast
  have xBytes : bytes c x = bytes c c.state := by
    dsimp only [x, w, v, u]
    rw [branch_bytes, branch_bytes, advance_data, branch_bytes, sel.memory]
  by_cases endOfList : i = 4
  · have go : skip = false := by simp [skip, branchCond, endOfList]
    have xPc : x.regs.get? .PC = some (atOffset load.actualEntry 152) := by
      have h := branch_pc load w 148 4 154 skip
      rw [show (if skip then 154 else 148+4) = 152 by rw [go]; rfl] at h
      exact h
    let t := advance load x 152 2 .a4 (slotPtr c 3)
    have step152 : transition load x (siteObs load 152 2) t := by
      have first : ScratchGPR.get x .a4 = some (slotPtr c 4) := by
        rw [← endOfList]
        exact (xReg .a4 (by decide)).trans (sel.regs .a4 (by decide))
      have fetched := step_addi input.1 input.2 xLive (by decide +kernel : 152 ∈ offsets) xPc (-16)
        (.Regidx 14) .a4 (slotPtr c 4) rfl (stage_read _ _ _ _ .a4 _ first)
      change transition load x (siteObs load 152 2)
        (advance load x 152 2 .a4 (slotPtr c 4 + (-16 : Address))) at fetched
      have eq : slotPtr c 4 + (-16 : Address) = slotPtr c 3 := by
        rw [← (slot_advance c 3 : slotPtr c 3 + 16#64 = slotPtr c 4), BitVec.add_assoc]
        exact BitVec.add_zero _
      rw [eq] at fetched
      exact fetched
    have keep (r : ScratchGPR) (n4 : r ≠ .a4) (n7 : r ≠ .a7) : ScratchGPR.get t r = ScratchGPR.get s r :=
      (advance_other _ _ _ _ _ _ _ n4).trans (xReg r n7)
    refine ⟨t, ?_, ⟨advance_live xLive 152 2 .a4 _, advance_pc _ _ _ _ _ _,
      (keep .a0 (by decide) (by decide)).trans (sel.regs .a0 (by decide)),
      (keep .a1 (by decide) (by decide)).trans (sel.regs .a1 (by decide)),
      (keep .a2 (by decide) (by decide)).trans (sel.regs .a2 (by decide)), ?_,
      (advance_other _ _ _ _ _ _ _ (by decide)).trans xPast, ?_⟩⟩
    · simp only [lossDispatchTrace, if_pos endOfList]
      exact .next step110 (.next step142 (.next step144 (.next step148 (.next step152 (.nil _)))))
    · rw [show min i 3 = 3 by omega]
      exact advance_reg _ _ _ _ _ _
    · dsimp only [t]
      rw [advance_data, xBytes]
  · have neq := slot_distinct c i 4 (by omega) (by omega) endOfList
    have go : skip = true := by simp [skip, branchCond, neq]
    have xPc : x.regs.get? .PC = some (atOffset load.actualEntry 154) := by
      have h := branch_pc load w 148 4 154 skip
      rw [show (if skip then 154 else 148+4) = 154 by rw [go]; rfl] at h
      exact h
    refine ⟨x, ?_, ⟨xLive, xPc, (xReg .a0 (by decide)).trans (sel.regs .a0 (by decide)),
      (xReg .a1 (by decide)).trans (sel.regs .a1 (by decide)),
      (xReg .a2 (by decide)).trans (sel.regs .a2 (by decide)), ?_, xPast, xBytes⟩⟩
    · simp only [lossDispatchTrace, if_neg endOfList, List.append_nil]
      exact .next step110 (.next step142 (.next step144 (.next step148 (.nil _))))
    · rw [show min i 3 = i by omega]
      exact (xReg .a4 (by decide)).trans (sel.regs .a4 (by decide))

end Quic.RangesAdd.RISCV64
