import Proofs.QuicRangesAddRISCV64Shift

noncomputable section

namespace Quic.RangesAdd.RISCV64

open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Obs Chain)

attribute [local irreducible] bytes listBytes

structure CompactRegisters (load : Load .linuxRV) (c : Invocation) (s : RAMMachine)
    (source target pcOff : Nat) : Prop where
  live : stable c s
  pc : s.regs.get? .PC = some (atOffset load.actualEntry pcOff)
  past : ScratchGPR.get s .a5 = some (slotPtr c (activeCount c))
  src : ScratchGPR.get s .a6 = some (slotPtr c source)
  dst : ScratchGPR.get s .a7 = some (slotPtr c target)

def clampTrace (load : Load .linuxRV) (endOfList : Bool) : List Obs :=
  [siteObs load 198 4] ++ if endOfList then [siteObs load 202 2] else []

theorem clamp_source (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (src dst : Nat)
    (input : Entered registered load c) (regs : CompactRegisters load c s src dst 198)
    (srcBound : src ≤ activeCount c) (nonzero : 0 < activeCount c) :
    ∃ t, Chain (transition load) s (clampTrace load (src == activeCount c)) t ∧
      CompactRegisters load c t (min src (activeCount c - 1)) dst 204 ∧
      (∀ r : ScratchGPR, r ≠ .a6 → ScratchGPR.get t r = ScratchGPR.get s r) ∧
      bytes c t = bytes c s := by
  let taken := branchCond (slotPtr c src) (slotPtr c (activeCount c)) .BNE
  let u := branchState load s 198 4 204 taken
  have step198 : transition load s (siteObs load 198 4) u :=
    step_branch input.1 input.2 regs.live (by decide +kernel) regs.pc 6 .a6 .a5 _ _ .BNE
      (by simp) rfl regs.src regs.past (by decide) (by decide)
  have uLive : stable c u := branch_live (load := load) regs.live 198 4 204 taken
  by_cases atEnd : src = activeCount c
  · have flag : taken = false := by simp [taken, branchCond, atEnd]
    have uPc : u.regs.get? .PC = some (atOffset load.actualEntry 202) := by
      have h := branch_pc load s 198 4 204 taken
      rw [show (if taken then 204 else 198+4) = 202 by rw [flag]; rfl] at h
      exact h
    let t := advance load u 202 2 .a6 (slotPtr c (src - 1))
    have uSrc : ScratchGPR.get u .a6 = some (slotPtr c src) :=
      (branch_reg _ _ _ _ _ _ _).trans regs.src
    have step202 : transition load u (siteObs load 202 2) t := by
      have fetched := step_addi input.1 input.2 uLive (by decide +kernel : 202 ∈ offsets) uPc (-16)
        (.Regidx 16) .a6 (slotPtr c src) rfl (stage_read _ _ _ _ .a6 _ uSrc)
      change transition load u (siteObs load 202 2)
        (advance load u 202 2 .a6 (slotPtr c src + (-16 : BitVec 12).signExtend 64)) at fetched
      have retreat : slotPtr c src + (-16 : BitVec 12).signExtend 64 = slotPtr c (src - 1) := by
        have positive : src - 1+1 = src := by omega
        change slotPtr c src + (-16 : Address) = _
        rw [← positive, ← slot_advance, BitVec.add_assoc]
        exact BitVec.add_zero _
      rw [retreat] at fetched
      exact fetched
    have preserved (r : ScratchGPR) (n6 : r ≠ .a6) : ScratchGPR.get t r = ScratchGPR.get s r :=
      (advance_other _ _ _ _ _ _ _ n6).trans (branch_reg _ _ _ _ _ _ _)
    refine ⟨t, ?_, ⟨advance_live uLive 202 2 .a6 _, advance_pc _ _ _ _ _ _,
      (preserved .a5 (by decide)).trans regs.past, ?_, (preserved .a7 (by decide)).trans regs.dst⟩,
      preserved, ?_⟩
    · simp only [clampTrace, atEnd, beq_self_eq_true, if_true]
      exact .next step198 (.next step202 (.nil _))
    · have cut : min src (activeCount c - 1) = src - 1 := by omega
      rw [cut]
      exact advance_reg _ _ _ _ _ _
    · dsimp only [t, u]
      rw [advance_data, branch_bytes]
  · have neq := slot_distinct c src (activeCount c) srcBound (Nat.le_refl _) atEnd
    have flag : taken = true := by simp [taken, branchCond, neq]
    have uPc : u.regs.get? .PC = some (atOffset load.actualEntry 204) := by
      have h := branch_pc load s 198 4 204 taken
      rw [show (if taken then 204 else 198+4) = 204 by rw [flag]; rfl] at h
      exact h
    refine ⟨u, ?_, ⟨uLive, uPc, (branch_reg _ _ _ _ _ _ _).trans regs.past, ?_,
      (branch_reg _ _ _ _ _ _ _).trans regs.dst⟩, fun r _ => branch_reg _ _ _ _ _ _ r,
      branch_bytes _ _ _ _ _ _ _⟩
    · simp [clampTrace, beq_eq_false_iff_ne.mpr atEnd]
      exact .next step198 (.nil _)
    · rw [Nat.min_eq_left (by omega : src ≤ activeCount c - 1)]
      exact (branch_reg _ _ _ _ _ _ _).trans regs.src


def compactIterationTrace (load : Load .linuxRV) (c : Invocation) (src dst : Nat) : List Obs :=
  [siteObs load 194 4] ++ clampTrace load (src == activeCount c) ++
    compactRowTrace load c (min src (activeCount c - 1)) dst ++
    [siteObs load 220 2, siteObs load 222 2, siteObs load 224 2]

set_option maxHeartbeats 4000000 in
theorem compact_iteration (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (src dst : Nat)
    (input : Entered registered load c) (valid : validRequest c)
    (regs : CompactRegisters load c s src dst 194)
    (forward : dst < src) (srcBound : src ≤ activeCount c) :
    let actual := min src (activeCount c - 1)
    ∃ t, Chain (transition load) s (compactIterationTrace load c src dst) t ∧
      CompactRegisters load c t (actual+1) (dst+1) 194 ∧
      (∀ r : ScratchGPR, r ≠ .a6 → r ≠ .a7 → r ≠ .t0 → ScratchGPR.get t r = ScratchGPR.get s r) ∧
      bytes c t = copySlotBytes (bytes c s)
        (RangesRemove.slotAddress c.list.toNat dst) (RangesRemove.slotAddress c.list.toNat actual) := by
  let endTest := branchCond (slotPtr c dst) (slotPtr c (activeCount c)) .BEQ
  let u := branchState load s 194 4 226 endTest
  have ne := slot_distinct c dst (activeCount c) (by omega) (Nat.le_refl _) (by omega)
  have flag : endTest = false := beq_eq_false_iff_ne.mpr ne
  have step194 : transition load s (siteObs load 194 4) u :=
    step_branch input.1 input.2 regs.live (by decide +kernel) regs.pc 32 .a7 .a5 _ _ .BEQ
      (by simp) rfl regs.dst regs.past (by decide) (by decide)
  have uPc : u.regs.get? .PC = some (atOffset load.actualEntry 198) := by
    have h := branch_pc load s 194 4 226 endTest
    rw [show (if endTest then 226 else 194+4) = 198 by rw [flag]; rfl] at h
    exact h
  have uRegs : CompactRegisters load c u src dst 198 :=
    ⟨branch_live (load := load) regs.live 194 4 226 endTest, uPc,
      (branch_reg _ _ _ _ _ _ _).trans regs.past, (branch_reg _ _ _ _ _ _ _).trans regs.src,
      (branch_reg _ _ _ _ _ _ _).trans regs.dst⟩
  obtain ⟨v, clamp, vRegs, vPreserved, vBytes⟩ := clamp_source load c u src dst input uRegs srcBound (by omega)
  let actual := min src (activeCount c - 1)
  have inside : actual < (requestWord c 16).toNat := by
    have h := valid.2.1
    dsimp only [actual]
    omega
  obtain ⟨w, move, wLive, wPc, wRegs, wBytes⟩ := compact_row load c v actual dst input valid
    vRegs.live vRegs.pc vRegs.src vRegs.dst (by dsimp only [actual]; omega) inside
  let x := advance load w 220 2 .a6 (slotPtr c (actual+1))
  have step220 : transition load w (siteObs load 220 2) x := by
    have source := (wRegs .a6 (by decide)).trans vRegs.src
    have fetched := step_addi input.1 input.2 wLive (by decide +kernel : 220 ∈ offsets) wPc 16
      (.Regidx 16) .a6 (slotPtr c actual) rfl (stage_read _ _ _ _ .a6 _ source)
    change transition load w (siteObs load 220 2) (advance load w 220 2 .a6 (slotPtr c actual + 16#64))
      at fetched
    rw [slot_advance] at fetched
    exact fetched
  have xLive : stable c x := advance_live wLive 220 2 .a6 _
  let y := advance load x 222 2 .a7 (slotPtr c (dst+1))
  have step222 : transition load x (siteObs load 222 2) y := by
    have target := (advance_other load w 220 2 .a6 .a7 (slotPtr c (actual+1)) (by decide)).trans
      ((wRegs .a7 (by decide)).trans vRegs.dst)
    have fetched := step_addi input.1 input.2 xLive (by decide +kernel : 222 ∈ offsets)
      (advance_pc load w 220 2 .a6 _) 16 (.Regidx 17) .a7 (slotPtr c dst) rfl
      (stage_read _ _ _ _ .a7 _ target)
    change transition load x (siteObs load 222 2) (advance load x 222 2 .a7 (slotPtr c dst + 16#64))
      at fetched
    rw [slot_advance] at fetched
    exact fetched
  have yLive : stable c y := advance_live xLive 222 2 .a7 _
  let t := branchState load y 224 2 194 true
  have step224 : transition load y (siteObs load 224 2) t :=
    step_jump input.1 input.2 yLive (by decide +kernel) (advance_pc _ _ _ _ _ _)
      (-30) rfl (by decide) (by decide)
  have preserved (r : ScratchGPR) (n6 : r ≠ .a6) (n7 : r ≠ .a7) (nt : r ≠ .t0) :
      ScratchGPR.get t r = ScratchGPR.get s r := by
    dsimp only [t, y, x]
    rw [branch_reg, advance_other _ _ _ _ _ _ _ n7, advance_other _ _ _ _ _ _ _ n6,
      wRegs r nt, vPreserved r n6, branch_reg]
  refine ⟨t, ?_, ⟨branch_live (load := load) yLive 224 2 194 true, branch_pc _ _ _ _ _ _,
    (preserved .a5 (by decide) (by decide) (by decide)).trans regs.past, ?_, ?_⟩, preserved, ?_⟩
  · exact chain_join (chain_join (.next step194 clamp) move)
      (.next step220 (.next step222 (.next step224 (.nil _))))
  · dsimp only [t, y, x]
    rw [branch_reg, advance_other _ _ _ _ _ _ _ (by decide : ScratchGPR.a6 ≠ .a7)]
    exact advance_reg _ _ _ _ _ _
  · dsimp only [t, y]
    rw [branch_reg]
    exact advance_reg _ _ _ _ _ _
  · dsimp only [t, y, x]
    rw [branch_bytes, advance_data, advance_data, wBytes, vBytes]
    dsimp only [u]
    rw [branch_bytes]

end Quic.RangesAdd.RISCV64
