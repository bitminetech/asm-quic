import Proofs.QuicRangesAddRISCV64Splice

noncomputable section

namespace Quic.RangesAdd.RISCV64

open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Obs Chain)

attribute [local irreducible] bytes listBytes

def chooseTrace (load : Load .linuxRV) (off : Nat) (skip : Bool) : List Obs :=
  [siteObs load off 4] ++ if skip then [] else [siteObs load (off+4) 2]

set_option maxHeartbeats 3000000 in
theorem choose_endpoint (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (off : Nat)
    (input : Entered registered load c) (live : Tracked c s)
    (pc : s.regs.get? .PC = some (atOffset load.actualEntry off))
    (left right src dst : ScratchGPR) (x y old new : Address)
    (branchMember : off ∈ offsets) (moveMember : off+4 ∈ offsets)
    (branchListed : expandedAt off = some (4, .BTYPE (6, right.index, left.index, .BGEU)))
    (moveListed : expandedAt (off + 4) = some (2, .RTYPE (src.index, .Regidx 0, dst.index, .ADD)))
    (xReg : ScratchGPR.get s left = some x) (yReg : ScratchGPR.get s right = some y)
    (oldReg : ScratchGPR.get s dst = some old) (newReg : ScratchGPR.get s src = some new)
    (address : BitVec.ofNat 64 off + (6 : BitVec 13).signExtend 64 = BitVec.ofNat 64 (off+6))
    (aligned : (off+6) % 2 = 0) :
    ∃ t, Chain (transition load) s (chooseTrace load off (decide (y.toNat ≤ x.toNat))) t ∧
      Tracked c t ∧ t.regs.get? .PC = some (atOffset load.actualEntry (off+6)) ∧
      ScratchGPR.get t dst = some (if y.toNat ≤ x.toNat then old else new) ∧
      (∀ r : ScratchGPR, r ≠ dst → ScratchGPR.get t r = ScratchGPR.get s r) ∧
      bytes c t = bytes c s := by
  let taken := branchCond x y .BGEU
  let u := branchState load s off 4 (off+6) taken
  have step : transition load s (siteObs load off 4) u :=
    step_branch input.1 input.2 live branchMember pc 6 left right x y .BGEU (by simp)
      branchListed xReg yReg address aligned
  have uLive : Tracked c u := branch_live (load := load) live off 4 (off+6) taken
  by_cases skip : y.toNat ≤ x.toNat
  · have flag : taken = true := by simp [taken, branchCond, skip]
    have uPc : u.regs.get? .PC = some (atOffset load.actualEntry (off+6)) := by
      have h := branch_pc load s off 4 (off+6) taken
      rw [show (if taken then off+6 else off+4) = off+6 by rw [flag]; rfl] at h
      exact h
    refine ⟨u, ?_, uLive, uPc, ?_, fun r _ => branch_reg _ _ _ _ _ _ r, branch_bytes _ _ _ _ _ _ _⟩
    · simp only [chooseTrace, decide_eq_true skip, if_true, List.append_nil]
      exact .next step (.nil _)
    · rw [if_pos skip]
      exact (branch_reg _ _ _ _ _ _ _).trans oldReg
  · have flag : taken = false := by simp [taken, branchCond, skip]
    have uPc : u.regs.get? .PC = some (atOffset load.actualEntry (off+4)) := by
      have h := branch_pc load s off 4 (off+6) taken
      rw [show (if taken then off+6 else off+4) = off+4 by rw [flag]; rfl] at h
      exact h
    let t := advance load u (off+4) 2 dst new
    have source : ScratchGPR.get u src = some new := (branch_reg _ _ _ _ _ _ _).trans newReg
    have moved : transition load u (siteObs load (off+4) 2) t := by
      have fetched := step_add input.1 input.2 uLive moveMember uPc (.Regidx 0) src.index dst 0 new
        moveListed (read_zero _) (stage_read _ _ _ _ src _ source)
      change transition load u (siteObs load (off+4) 2) (advance load u (off+4) 2 dst (0#64 + new))
        at fetched
      rw [BitVec.zero_add] at fetched
      exact fetched
    refine ⟨t, ?_, advance_live uLive (off+4) 2 dst new, ?_, ?_,
      fun r nr => (advance_other _ _ _ _ _ _ _ nr).trans (branch_reg _ _ _ _ _ _ _), ?_⟩
    · simp only [chooseTrace, decide_eq_false skip]
      exact .next step (.next moved (.nil _))
    · have h := advance_pc load u (off+4) 2 dst new
      rwa [show off+4+2 = off+6 by omega] at h
    · rw [if_neg skip]
      exact advance_reg _ _ _ _ _ _
    · dsimp only [t, u]
      rw [advance_data, branch_bytes]


theorem max_endpoint (a b : Address) :
    (if b.toNat ≤ a.toNat then a else b) = (if a ≤ b then b else a) := by
  change (if b.toNat ≤ a.toNat then a else b) = (if a.toNat ≤ b.toNat then b else a)
  by_cases ab : a.toNat ≤ b.toNat <;> by_cases ba : b.toNat ≤ a.toNat
  · rw [if_pos ba, if_pos ab]
    exact BitVec.eq_of_toNat_eq (Nat.le_antisymm ab ba)
  · rw [if_neg ba, if_pos ab]
  · rw [if_pos ba, if_neg ab]
  · omega

def incoming (c : Invocation) : Interval := ⟨requestWord c 0, requestWord c 8⟩

structure MergeRegisters (load : Load .linuxRV) (c : Invocation) (s : RAMMachine)
    (first past : Nat) (interval : Interval) : Prop where
  live : Tracked c s
  pc : s.regs.get? .PC = some (atOffset load.actualEntry 82)
  list : ScratchGPR.get s .a0 = some c.list
  start : ScratchGPR.get s .a1 = some interval.start
  stop : ScratchGPR.get s .a2 = some interval.stop
  count : ScratchGPR.get s .a3 = some (BitVec.ofNat 64 (activeCount c + first + 1 - past))
  firstReg : ScratchGPR.get s .a4 = some (slotPtr c first)
  pastReg : ScratchGPR.get s .a5 = some (slotPtr c (activeCount c))
  source : ScratchGPR.get s .a6 = some (slotPtr c past)
  memory : bytes c s = bytes c c.state

def mergeSetupTrace (load : Load .linuxRV) (c : Invocation) (i : Nat) : List Obs :=
  chooseTrace load 66 (decide ((incoming c).start ≤ (row c i).start)) ++
    chooseTrace load 72 (decide ((row c i).stop ≤ (incoming c).stop)) ++ [siteObs load 78 4]

set_option maxHeartbeats 4000000 in
theorem merge_setup (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (i : Nat)
    (input : Entered registered load c) (sel : ScanSelected load c s i 66)
    (startReg : ScratchGPR.get s .a7 = some (row c i).start)
    (stopReg : ScratchGPR.get s .t0 = some (row c i).stop) :
    ∃ t, Chain (transition load) s (mergeSetupTrace load c i) t ∧
      MergeRegisters load c t i (i+1) (hull (incoming c) (row c i)) := by
  obtain ⟨u, lo, uLive, uPc, uStart, uRegs, uBytes⟩ :=
    choose_endpoint load c s 66 input sel.live sel.pc .a7 .a1 .a7 .a1
      (row c i).start (incoming c).start (incoming c).start (row c i).start
      (by decide +kernel) (by decide +kernel) rfl rfl startReg
      (sel.regs .a1 (by decide)) (sel.regs .a1 (by decide)) startReg (by decide) (by decide)
  have uOld : ScratchGPR.get u .a2 = some (incoming c).stop :=
    (uRegs .a2 (by decide)).trans (sel.regs .a2 (by decide))
  have uNew : ScratchGPR.get u .t0 = some (row c i).stop := (uRegs .t0 (by decide)).trans stopReg
  obtain ⟨v, hi, vLive, vPc, vStop, vRegs, vBytes⟩ :=
    choose_endpoint load c u 72 input uLive uPc .a2 .t0 .t0 .a2
      (incoming c).stop (row c i).stop (incoming c).stop (row c i).stop
      (by decide +kernel) (by decide +kernel) rfl rfl uOld uNew uOld uNew (by decide) (by decide)
  have keep (r : ScratchGPR) (n1 : r ≠ .a1) (n2 : r ≠ .a2) :
      ScratchGPR.get v r = ScratchGPR.get s r := (vRegs r n2).trans (uRegs r n1)
  let t := advance load v 78 4 .a6 (slotPtr c (i+1))
  have step78 : transition load v (siteObs load 78 4) t := by
    have cursor := (keep .a4 (by decide) (by decide)).trans (sel.regs .a4 (by decide))
    have fetched := step_addi input.1 input.2 vLive (by decide +kernel : 78 ∈ offsets) vPc 16
      (.Regidx 14) .a6 (slotPtr c i) rfl (stage_read _ _ _ _ .a4 _ cursor)
    change transition load v (siteObs load 78 4) (advance load v 78 4 .a6 (slotPtr c i + 16#64))
      at fetched
    rw [slot_advance] at fetched
    exact fetched
  have preserved (r : ScratchGPR) (n1 : r ≠ .a1) (n2 : r ≠ .a2) (n6 : r ≠ .a6) :
      ScratchGPR.get t r = ScratchGPR.get s r :=
    (advance_other _ _ _ _ _ _ _ n6).trans (keep r n1 n2)
  refine ⟨t, chain_join (chain_join lo hi) (.next step78 (.nil _)),
    ⟨advance_live vLive 78 4 .a6 _, advance_pc _ _ _ _ _ _, ?_, ?_, ?_, ?_, ?_, ?_,
      advance_reg _ _ _ _ _ _, ?_⟩⟩
  · exact (preserved .a0 (by decide) (by decide) (by decide)).trans (sel.regs .a0 (by decide))
  · simp only [hull, BitVec.le_def]
    exact (advance_other load v 78 4 .a6 .a1 (slotPtr c (i+1)) (by decide)).trans
      ((vRegs .a1 (by decide)).trans uStart)
  · have h : ScratchGPR.get t .a2 = some (if (row c i).stop.toNat ≤ (incoming c).stop.toNat then
        (incoming c).stop else (row c i).stop) :=
      (advance_other load v 78 4 .a6 .a2 (slotPtr c (i+1)) (by decide)).trans vStop
    rw [h, max_endpoint]
    simp only [hull, BitVec.le_def]
  · rw [show activeCount c + i+1 - (i+1) = activeCount c by omega]
    exact (preserved .a3 (by decide) (by decide) (by decide)).trans (sel.regs .a3 (by decide))
  · exact (preserved .a4 (by decide) (by decide) (by decide)).trans (sel.regs .a4 (by decide))
  · exact (preserved .a5 (by decide) (by decide) (by decide)).trans (sel.regs .a5 (by decide))
  · dsimp only [t]
    rw [advance_data, vBytes, uBytes, sel.memory]

end Quic.RangesAdd.RISCV64
