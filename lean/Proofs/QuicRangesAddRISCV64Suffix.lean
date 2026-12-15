import Proofs.QuicRangesAddRISCV64Merge

noncomputable section

namespace Quic.RangesAdd.RISCV64

open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Obs Chain)

attribute [local irreducible] bytes listBytes

structure MergeTest (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (first past : Nat)
    (interval : Interval) (off : Nat) : Prop where
  live : Tracked c s
  pc : s.regs.get? .PC = some (atOffset load.actualEntry off)
  list : ScratchGPR.get s .a0 = some c.list
  start : ScratchGPR.get s .a1 = some interval.start
  stop : ScratchGPR.get s .a2 = some interval.stop
  count : ScratchGPR.get s .a3 = some (BitVec.ofNat 64 (activeCount c + first + 1 - past))
  firstReg : ScratchGPR.get s .a4 = some (slotPtr c first)
  pastReg : ScratchGPR.get s .a5 = some (slotPtr c (activeCount c))
  source : ScratchGPR.get s .a6 = some (slotPtr c past)
  memory : bytes c s = bytes c c.state

def mergeTestTrace (load : Load .linuxRV) (c : Invocation) (past : Nat) : List Obs :=
  [siteObs load 82 4] ++ if past = activeCount c then []
    else [siteObs load 86 4 [⟨.read, slotPtr c past, 8⟩], siteObs load 90 4]

set_option maxHeartbeats 3000000 in
theorem merge_test (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (first past : Nat)
    (interval : Interval) (input : Entered registered load c) (valid : validRequest c)
    (regs : MergeRegisters load c s first past interval) (pastBound : past ≤ activeCount c) :
    ∃ t, Chain (transition load) s (mergeTestTrace load c past) t ∧
      MergeTest load c t first past interval
        (if past = activeCount c ∨ interval.stop < (row c past).start then 186 else 94) := by
  let taken := branchCond (slotPtr c past) (slotPtr c (activeCount c)) .BEQ
  let u := branchState load s 82 4 186 taken
  have step82 : transition load s (siteObs load 82 4) u :=
    step_branch input.1 input.2 regs.live (by decide +kernel) regs.pc 104 .a6 .a5 _ _ .BEQ
      (by simp) rfl regs.source regs.pastReg (by decide) (by decide)
  have uLive : Tracked c u := branch_live (load := load) regs.live 82 4 186 taken
  have uReg (r : ScratchGPR) : ScratchGPR.get u r = ScratchGPR.get s r := branch_reg _ _ _ _ _ _ r
  have uBytes : bytes c u = bytes c c.state := (branch_bytes _ _ _ _ _ _ _).trans regs.memory
  by_cases atEnd : past = activeCount c
  · have flag : taken = true := by simp [taken, branchCond, atEnd]
    have uPc : u.regs.get? .PC = some (atOffset load.actualEntry 186) := by
      have h := branch_pc load s 82 4 186 taken
      rw [show (if taken then 186 else 82+4) = 186 by rw [flag]; rfl] at h
      exact h
    have offEq : (if past = activeCount c ∨ interval.stop < (row c past).start then 186 else 94) = 186 :=
      if_pos (.inl atEnd)
    rw [offEq]
    simp only [mergeTestTrace, if_pos atEnd, List.append_nil]
    exact ⟨u, .next step82 (.nil _), ⟨uLive, uPc, (uReg .a0).trans regs.list,
      (uReg .a1).trans regs.start, (uReg .a2).trans regs.stop, (uReg .a3).trans regs.count,
      (uReg .a4).trans regs.firstReg, (uReg .a5).trans regs.pastReg, (uReg .a6).trans regs.source, uBytes⟩⟩
  · have ne := slot_distinct c past (activeCount c) pastBound (Nat.le_refl _) atEnd
    have flag : taken = false := beq_eq_false_iff_ne.mpr ne
    have uPc : u.regs.get? .PC = some (atOffset load.actualEntry 86) := by
      have h := branch_pc load s 82 4 186 taken
      rw [show (if taken then 186 else 82+4) = 86 by rw [flag]; rfl] at h
      exact h
    let v := advance load u 86 4 .a7 (row c past).start
    have step86 : transition load u (siteObs load 86 4 [⟨.read, slotPtr c past, 8⟩]) v := by
      have fits := valid.2.1
      have fetched := read_slot_word input uLive valid (by decide +kernel : 86 ∈ offsets) uPc 0
        .a6 .a7 (slotPtr c past) past 0 rfl ((uReg .a6).trans regs.source) rfl (by omega) (.inl rfl)
      rw [uBytes] at fetched
      simpa only [BitVec.add_zero] using fetched
    have vLive : Tracked c v := advance_live uLive 86 4 .a7 _
    let leave := branchCond interval.stop (row c past).start .BLTU
    let t := branchState load v 90 4 186 leave
    have vReg (r : ScratchGPR) (nr : r ≠ .a7) : ScratchGPR.get v r = ScratchGPR.get s r :=
      (advance_other _ _ _ _ _ _ _ nr).trans (uReg r)
    have step90 : transition load v (siteObs load 90 4) t :=
      step_branch input.1 input.2 vLive (by decide +kernel) (advance_pc _ _ _ _ _ _) 96 .a2 .a7
        interval.stop (row c past).start .BLTU (by simp) rfl
        ((vReg .a2 (by decide)).trans regs.stop) (advance_reg _ _ _ _ _ _) (by decide) (by decide)
    have preserved (r : ScratchGPR) (nr : r ≠ .a7) : ScratchGPR.get t r = ScratchGPR.get s r :=
      (branch_reg _ _ _ _ _ _ _).trans (vReg r nr)
    refine ⟨t, ?_, ⟨branch_live (load := load) vLive 90 4 186 leave, ?_,
      (preserved .a0 (by decide)).trans regs.list, (preserved .a1 (by decide)).trans regs.start,
      (preserved .a2 (by decide)).trans regs.stop, (preserved .a3 (by decide)).trans regs.count,
      (preserved .a4 (by decide)).trans regs.firstReg, (preserved .a5 (by decide)).trans regs.pastReg,
      (preserved .a6 (by decide)).trans regs.source, ?_⟩⟩
    · simp only [mergeTestTrace, if_neg atEnd]
      exact .next step82 (.next step86 (.next step90 (.nil _)))
    · exact branch_pc _ _ _ _ _ leave |>.trans (by simp [leave, branchCond, atEnd, BitVec.lt_def])
    · dsimp only [t, v]
      rw [branch_bytes, advance_data, uBytes]


def mergeRowTrace (load : Load .linuxRV) (c : Invocation) (past : Nat) (interval : Interval) : List Obs :=
  [siteObs load 94 4 [⟨.read, slotPtr c past + 8#64, 8⟩]] ++
    chooseTrace load 98 (decide ((row c past).stop ≤ interval.stop)) ++
    [siteObs load 104 2, siteObs load 106 2, siteObs load 108 2]

set_option maxHeartbeats 4000000 in
theorem merge_row (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (first past : Nat)
    (interval : Interval) (input : Entered registered load c) (valid : validRequest c)
    (regs : MergeTest load c s first past interval 94) (inside : past < activeCount c)
    (startOrdered : interval.start ≤ (row c past).start) :
    ∃ t, Chain (transition load) s (mergeRowTrace load c past interval) t ∧
      MergeRegisters load c t first (past+1) (hull interval (row c past)) := by
  let u := advance load s 94 4 .t0 (row c past).stop
  have step94 : transition load s (siteObs load 94 4 [⟨.read, slotPtr c past + 8#64, 8⟩]) u := by
    have cap := valid.2.1
    have fetched := read_slot_word input regs.live valid (by decide +kernel : 94 ∈ offsets) regs.pc
      8 .a6 .t0 (slotPtr c past) past 8 rfl regs.source rfl (by omega) (.inr rfl)
    rw [regs.memory] at fetched
    exact fetched
  have uLive : Tracked c u := advance_live regs.live 94 4 .t0 _
  have uStop : ScratchGPR.get u .a2 = some interval.stop :=
    (advance_other _ _ _ _ _ _ _ (by decide)).trans regs.stop
  have uRow : ScratchGPR.get u .t0 = some (row c past).stop := advance_reg _ _ _ _ _ _
  obtain ⟨v, extent, vLive, vPc, vStop, vRegs, vMem⟩ :=
    choose_endpoint load c u 98 input uLive (advance_pc _ _ _ _ _ _) .a2 .t0 .t0 .a2
      interval.stop (row c past).stop interval.stop (row c past).stop
      (by decide +kernel) (by decide +kernel) rfl rfl uStop uRow uStop uRow (by decide) (by decide)
  let w := advance load v 104 2 .a6 (slotPtr c (past+1))
  have step104 : transition load v (siteObs load 104 2) w := by
    have source := (vRegs .a6 (by decide)).trans
      ((advance_other load s 94 4 .t0 .a6 (row c past).stop (by decide)).trans regs.source)
    have fetched := step_addi input.1 input.2 vLive (by decide +kernel : 104 ∈ offsets) vPc 16
      (.Regidx 16) .a6 (slotPtr c past) rfl (stage_read _ _ _ _ .a6 _ source)
    change transition load v (siteObs load 104 2) (advance load v 104 2 .a6 (slotPtr c past + 16#64))
      at fetched
    rw [slot_advance] at fetched
    exact fetched
  have wLive : Tracked c w := advance_live vLive 104 2 .a6 _
  let oldCount := BitVec.ofNat 64 (activeCount c + first + 1 - past)
  let newCount := BitVec.ofNat 64 (activeCount c + first + 1 - (past+1))
  let x := advance load w 106 2 .a3 newCount
  have step106 : transition load w (siteObs load 106 2) x := by
    have count : ScratchGPR.get w .a3 = some oldCount :=
      (advance_other _ _ _ _ _ _ _ (by decide)).trans ((vRegs .a3 (by decide)).trans
        ((advance_other _ _ _ _ _ _ _ (by decide)).trans regs.count))
    have fetched := step_addi input.1 input.2 wLive (by decide +kernel : 106 ∈ offsets)
      (advance_pc load v 104 2 .a6 (slotPtr c (past+1))) (-1) (.Regidx 13) .a3 oldCount rfl
      (stage_read _ _ _ _ .a3 _ count)
    change transition load w (siteObs load 106 2) (advance load w 106 2 .a3 (oldCount + (-1 : Address)))
      at fetched
    have math : oldCount + (-1 : Address) = newCount := by
      have succEq : activeCount c + first + 1 - past = (activeCount c + first + 1 - (past+1))+1 := by omega
      change BitVec.ofNat 64 (activeCount c + first + 1 - past) + (-1 : Address) =
        BitVec.ofNat 64 (activeCount c + first + 1 - (past+1))
      rw [succEq, BitVec.ofNat_add, BitVec.add_assoc]
      exact BitVec.add_zero _
    rw [math] at fetched
    exact fetched
  have xLive : Tracked c x := advance_live wLive 106 2 .a3 _
  let t := branchState load x 108 2 82 true
  have step108 : transition load x (siteObs load 108 2) t :=
    step_jump input.1 input.2 xLive (by decide +kernel) (advance_pc _ _ _ _ _ _)
      (-26) rfl (by decide) (by decide)
  have preserved (r : ScratchGPR) (n0 : r ≠ .t0) (n2 : r ≠ .a2) (n3 : r ≠ .a3) (n6 : r ≠ .a6) :
      ScratchGPR.get t r = ScratchGPR.get s r := by
    dsimp only [t, x, w, u]
    rw [branch_reg, advance_other _ _ _ _ _ _ _ n3, advance_other _ _ _ _ _ _ _ n6,
      vRegs r n2, advance_other _ _ _ _ _ _ _ n0]
  refine ⟨t, ?_, ⟨branch_live (load := load) xLive 108 2 82 true, branch_pc _ _ _ _ _ _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact chain_join (.next step94 extent) (.next step104 (.next step106 (.next step108 (.nil _))))
  · exact (preserved .a0 (by decide) (by decide) (by decide) (by decide)).trans regs.list
  · change ScratchGPR.get t .a1 = some (if interval.start ≤ (row c past).start then interval.start else _)
    rw [if_pos startOrdered]
    exact (preserved .a1 (by decide) (by decide) (by decide) (by decide)).trans regs.start
  · have h : ScratchGPR.get t .a2 = some (if (row c past).stop.toNat ≤ interval.stop.toNat then
        interval.stop else (row c past).stop) :=
      (branch_reg load x 108 2 82 true .a2).trans ((advance_other load w 106 2 .a3 .a2 newCount
        (by decide)).trans ((advance_other load v 104 2 .a6 .a2 (slotPtr c (past+1)) (by decide)).trans vStop))
    rw [h, max_endpoint]
    simp only [hull, BitVec.le_def]
  · dsimp only [t, x]
    rw [branch_reg]
    exact advance_reg _ _ _ _ _ _
  · exact (preserved .a4 (by decide) (by decide) (by decide) (by decide)).trans regs.firstReg
  · exact (preserved .a5 (by decide) (by decide) (by decide) (by decide)).trans regs.pastReg
  · dsimp only [t, x, w]
    rw [branch_reg, advance_other _ _ _ _ _ _ _ (by decide : ScratchGPR.a6 ≠ .a3)]
    exact advance_reg _ _ _ _ _ _
  · dsimp only [t, x, w, u]
    rw [branch_bytes, advance_data, advance_data, vMem, advance_data, regs.memory]


def mergeFold (c : Invocation) (j : Nat) (acc : Interval) : Nat → Interval
  | 0 => acc
  | n+1 => mergeFold c (j+1) (hull acc (row c j)) n

def mergeSuffixTrace (load : Load .linuxRV) (c : Invocation) (j : Nat) (acc : Interval) : Nat → List Obs
  | 0 => mergeTestTrace load c j
  | n+1 => (mergeTestTrace load c j ++ mergeRowTrace load c j acc) ++
      mergeSuffixTrace load c (j+1) (hull acc (row c j)) n

private theorem hull_bounds (a b : Interval) : (hull a b).start ≤ a.start ∧ a.stop ≤ (hull a b).stop := by
  simp only [hull, BitVec.le_def]
  split <;> split <;> omega

set_option maxHeartbeats 5000000 in
theorem merge_suffix (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (first j n : Nat)
    (acc : Interval) (input : Entered registered load c) (valid : validRequest c)
    (regs : MergeRegisters load c s first j acc) (bound : j+n ≤ activeCount c)
    (left : ∀ k, j ≤ k → k < j+n → acc.start ≤ (row c k).start)
    (right : ∀ k, j ≤ k → k < j+n → (row c k).start ≤ acc.stop)
    (last : j+n = activeCount c ∨ (mergeFold c j acc n).stop < (row c (j+n)).start) :
    ∃ t, Chain (transition load) s (mergeSuffixTrace load c j acc n) t ∧
      SpliceRegisters load c t ⟨first, j+n, mergeFold c j acc n⟩ ∧ bytes c t = bytes c c.state := by
  induction n generalizing j acc s with
  | zero =>
    obtain ⟨t, test, selected⟩ := merge_test load c s first j acc input valid regs bound
    have stop : j = activeCount c ∨ acc.stop < (row c j).start := last
    rw [if_pos stop] at selected
    exact ⟨t, test, ⟨selected.live, selected.pc, selected.list, selected.start, selected.stop,
      selected.count, selected.firstReg, selected.pastReg, selected.source⟩, selected.memory⟩
  | succ n ih =>
    obtain ⟨u, test, selected⟩ := merge_test load c s first j acc input valid regs (by omega)
    have touching := right j (by omega) (by omega)
    have go : ¬ (j = activeCount c ∨ acc.stop < (row c j).start) := by
      intro h
      rcases h with h | h
      · omega
      · exact (Nat.not_lt_of_ge touching) h
    rw [if_neg go] at selected
    obtain ⟨v, extended, updated⟩ := merge_row load c u first j acc input valid selected
      (by omega) (left j (by omega) (by omega))
    have kEq : j + 1 + n = j + (n+1) := by omega
    have stop : j+1+n = activeCount c ∨
        (mergeFold c (j+1) (hull acc (row c j)) n).stop < (row c (j+1+n)).start := by
      rw [kEq]
      exact last
    have edges := hull_bounds acc (row c j)
    obtain ⟨t, trailing, out, memory⟩ := ih v (j+1) (hull acc (row c j)) updated (by omega)
      (fun k lo hi => BitVec.le_trans edges.1 (left k (by omega) (by omega)))
      (fun k lo hi => BitVec.le_trans (right k (by omega) (by omega)) edges.2) stop
    refine ⟨t, chain_join (chain_join test extended) trailing, ?_, memory⟩
    rw [kEq] at out
    exact out

end Quic.RangesAdd.RISCV64
