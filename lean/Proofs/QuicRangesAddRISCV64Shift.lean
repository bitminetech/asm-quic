import Proofs.QuicRangesAddRISCV64Copy

noncomputable section

namespace Quic.RangesAdd.RISCV64

open LeanRV64D
open Quic.RISCV64.LinuxRAM
open Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Obs Chain)

attribute [local irreducible] bytes listBytes

def shiftBytes (before : ByteMemory) (first past : Nat) : ByteMemory :=
  fun a => if first + 16 ≤ a ∧ a < past + 16 then before (a - 16) else before a

theorem backwards_copy_compose (before : ByteMemory) (first edge : Nat) (hasSlot : first ≤ edge) :
    shiftBytes (copySlotBytes before (edge + 16) edge) first edge =
      shiftBytes before first (edge + 16) := by
  funext a
  unfold shiftBytes copySlotBytes
  by_cases old : first + 16 ≤ a ∧ a < edge + 16
  · have inside : first + 16 ≤ a ∧ a < edge + 16 + 16 := by omega
    have below : ¬ (edge + 16 ≤ a - 16 ∧ a - 16 < edge + 32) := by omega
    simp [old, inside, below]
  · by_cases high : edge + 16 ≤ a ∧ a < edge + 32
    · have inside : first + 16 ≤ a ∧ a < edge + 16 + 16 := by omega
      simp only [if_neg old, if_pos high, if_pos inside, show edge + (a - (edge + 16)) = a - 16 by omega]
    · have outside : ¬ (first + 16 ≤ a ∧ a < edge + 16 + 16) := by omega
      simp [old, high, outside]

private theorem slot_retreat (c : Invocation) (i : Nat) :
    slotPtr c (i+1) + (-16 : BitVec 12).signExtend 64 = slotPtr c i := by
  change slotPtr c (i+1) + (-16 : Address) = slotPtr c i
  rw [← slot_advance, BitVec.add_assoc]
  exact BitVec.add_zero _

def shiftRowTrace (load : Load .linuxRV) (c : Invocation) (src : Nat) : List Obs :=
  [siteObs load 118 4, siteObs load 122 2] ++ insertRowTrace load c src ++ [siteObs load 140 2]

def shiftTrace (load : Load .linuxRV) (c : Invocation) (first : Nat) : Nat → List Obs
  | 0 => [siteObs load 118 4]
  | n+1 => shiftRowTrace load c (first+n) ++ shiftTrace load c first n

structure ShiftRegisters (load : Load .linuxRV) (c : Invocation) (s : RAMMachine)
    (first cursor : Nat) : Prop where
  live : Tracked c s
  pc : s.regs.get? .PC = some (atOffset load.actualEntry 118)
  firstReg : ScratchGPR.get s .a4 = some (slotPtr c first)
  cursorReg : ScratchGPR.get s .a6 = some (slotPtr c cursor)

set_option maxHeartbeats 4000000 in
theorem shift_row (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (first src : Nat)
    (input : Entered registered load c) (valid : validRequest c) (regs : ShiftRegisters load c s first (src+1))
    (before : first ≤ src) (withinCount : src+1 ≤ activeCount c)
    (withinCap : src+1 < (requestWord c 16).toNat) :
    ∃ t, Chain (transition load) s (shiftRowTrace load c src) t ∧
      ShiftRegisters load c t first src ∧
      (∀ r : ScratchGPR, r ≠ .a6 → r ≠ .a7 → r ≠ .t0 → ScratchGPR.get t r = ScratchGPR.get s r) ∧
      bytes c t = copySlotBytes (bytes c s)
        (RangesRemove.slotAddress c.list.toNat (src+1)) (RangesRemove.slotAddress c.list.toNat src) := by
  let taken := branchCond (slotPtr c (src+1)) (slotPtr c first) .BEQ
  let u := branchState load s 118 4 226 taken
  have flag : taken = false := by
    change (slotPtr c (src+1) == slotPtr c first) = false
    exact beq_eq_false_iff_ne.mpr (slot_distinct c _ _ withinCount (by omega) (by omega))
  have step118 : transition load s (siteObs load 118 4) u :=
    step_branch (dest := 226) input.1 input.2 regs.live (by decide +kernel) regs.pc 108 .a6 .a4
      (slotPtr c (src+1)) (slotPtr c first) .BEQ (by simp) rfl regs.cursorReg regs.firstReg
      (by decide) (by decide)
  have uPc : u.regs.get? .PC = some (atOffset load.actualEntry 122) := by
    have h := branch_pc load s 118 4 226 taken
    rw [show (if taken then 226 else 118 + 4) = 122 by rw [flag]; rfl] at h
    exact h
  have uLive : Tracked c u := branch_live (load := load) regs.live 118 4 226 taken
  have uCursor : ScratchGPR.get u .a6 = some (slotPtr c (src+1)) :=
    (branch_reg _ _ _ _ _ _ _).trans regs.cursorReg
  let v := advance load u 122 2 .a6 (slotPtr c src)
  have step122 : transition load u (siteObs load 122 2) v := by
    have fetched := step_addi input.1 input.2 uLive (by decide +kernel : 122 ∈ offsets) uPc (-16)
      (.Regidx 16) .a6 (slotPtr c (src+1)) rfl (stage_read _ _ _ _ .a6 _ uCursor)
    change transition load u (siteObs load 122 2)
      (advance load u 122 2 .a6 (slotPtr c (src+1) + (-16 : BitVec 12).signExtend 64)) at fetched
    rw [slot_retreat] at fetched
    exact fetched
  obtain ⟨w, moves, wLive, wPc, wRegs, wBytes⟩ := insert_row load c v src input valid
    (advance_live uLive 122 2 .a6 _) (advance_pc _ _ _ _ _ _) (advance_reg _ _ _ _ _ _) withinCap
  let t := branchState load w 140 2 118 true
  have step140 : transition load w (siteObs load 140 2) t :=
    step_jump input.1 input.2 wLive (by decide +kernel) wPc (-22) rfl (by decide) (by decide)
  have preserved (r : ScratchGPR) (n6 : r ≠ .a6) (n7 : r ≠ .a7) (nt : r ≠ .t0) :
      ScratchGPR.get t r = ScratchGPR.get s r := by
    dsimp only [t]
    rw [branch_reg, wRegs r nt n7]
    exact (advance_other _ _ _ _ _ _ _ n6).trans (branch_reg _ _ _ _ _ _ _)
  refine ⟨t, ?_, ⟨branch_live (load := load) wLive 140 2 118 true, branch_pc _ _ _ _ _ _,
    (preserved .a4 (by decide) (by decide) (by decide)).trans regs.firstReg, ?_⟩, preserved, ?_⟩
  · exact chain_join (Chain.next step118 (.next step122 moves)) (Chain.next step140 (.nil _))
  · dsimp only [t]
    rw [branch_reg, wRegs .a6 (by decide) (by decide)]
    exact advance_reg _ _ _ _ _ _
  · dsimp only [t]
    rw [branch_bytes, wBytes]
    congr 1
    dsimp only [v, u]
    rw [advance_data, branch_bytes]


set_option maxHeartbeats 4000000 in
theorem shift_loop (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (first n : Nat)
    (input : Entered registered load c) (valid : validRequest c) (regs : ShiftRegisters load c s first (first+n))
    (withinCount : first+n ≤ activeCount c) (withinCap : first+n < (requestWord c 16).toNat) :
    ∃ t, Chain (transition load) s (shiftTrace load c first n) t ∧
      Tracked c t ∧ t.regs.get? .PC = some (atOffset load.actualEntry 226) ∧
      (∀ r : ScratchGPR, r ≠ .a6 → r ≠ .a7 → r ≠ .t0 → ScratchGPR.get t r = ScratchGPR.get s r) ∧
      bytes c t = shiftBytes (bytes c s) (RangesRemove.slotAddress c.list.toNat first)
        (RangesRemove.slotAddress c.list.toNat (first+n)) := by
  induction n generalizing s with
  | zero =>
    let taken := branchCond (slotPtr c first) (slotPtr c first) .BEQ
    let t := branchState load s 118 4 226 taken
    have flag : taken = true := by simp [taken, branchCond]
    have step118 : transition load s (siteObs load 118 4) t :=
      step_branch (dest := 226) input.1 input.2 regs.live (by decide +kernel) regs.pc 108 .a6 .a4
        (slotPtr c first) (slotPtr c first) .BEQ (by simp) rfl regs.cursorReg regs.firstReg
        (by decide) (by decide)
    have pc : t.regs.get? .PC = some (atOffset load.actualEntry 226) := by
      have h := branch_pc load s 118 4 226 taken
      rw [show (if taken then 226 else 118+4) = 226 by rw [flag]; rfl] at h
      exact h
    refine ⟨t, .next step118 (.nil _), branch_live (load := load) regs.live 118 4 226 taken, pc,
      fun r _ _ _ => branch_reg _ _ _ _ _ _ r, ?_⟩
    dsimp only [t]
    rw [branch_bytes]
    funext a
    apply Eq.symm
    exact if_neg (by simp)
  | succ n ih =>
    obtain ⟨u, prefixChain, uRegs, uPreserved, uBytes⟩ :=
      shift_row load c s first (first+n) input valid regs (by omega) withinCount withinCap
    obtain ⟨t, rest, live, pc, preserved, out⟩ :=
      ih u uRegs (by omega) (by omega)
    refine ⟨t, chain_join prefixChain rest, live, pc,
      fun r h6 h7 ht => (preserved r h6 h7 ht).trans (uPreserved r h6 h7 ht), ?_⟩
    let edge := RangesRemove.slotAddress c.list.toNat (first+n)
    have loc : RangesRemove.slotAddress c.list.toNat (first+(n+1)) = edge+16 := by
      simp only [edge, RangesRemove.slotAddress]
      omega
    have out' := backwards_copy_compose (bytes c s) (RangesRemove.slotAddress c.list.toNat first) edge
      (by dsimp only [edge, RangesRemove.slotAddress]; omega)
    rw [out, uBytes, show first + n + 1 = first + (n+1) by omega, loc]
    exact out'

end Quic.RangesAdd.RISCV64
