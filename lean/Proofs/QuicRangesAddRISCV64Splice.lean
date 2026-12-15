import Proofs.QuicRangesAddRISCV64Compact
import Proofs.QuicRangesAddReference

noncomputable section

namespace Quic.RangesAdd.RISCV64

open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Obs Chain)

attribute [local irreducible] bytes listBytes

structure SpliceRegisters (load : Load .linuxRV) (c : Invocation) (s : RAMMachine)
    (splice : Splice) : Prop where
  live : Tracked c s
  pc : s.regs.get? .PC = some (atOffset load.actualEntry 186)
  list : ScratchGPR.get s .a0 = some c.list
  start : ScratchGPR.get s .a1 = some splice.interval.start
  stop : ScratchGPR.get s .a2 = some splice.interval.stop
  count : ScratchGPR.get s .a3 = some (BitVec.ofNat 64 (activeCount c + splice.first + 1 - splice.past))
  first : ScratchGPR.get s .a4 = some (slotPtr c splice.first)
  past : ScratchGPR.get s .a5 = some (slotPtr c (activeCount c))
  source : ScratchGPR.get s .a6 = some (slotPtr c splice.past)

def compactSetupTrace (load : Load .linuxRV) (c : Invocation) (splice : Splice) : List Obs :=
  [siteObs load 186 4, siteObs load 190 4] ++ if splice.first+1 = splice.past then []
    else compactTrace load c splice.past (splice.first+1) (activeCount c - (splice.first+1))

set_option maxHeartbeats 4000000 in
theorem compact_setup (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (splice : Splice)
    (input : Entered registered load c) (valid : validRequest c) (regs : SpliceRegisters load c s splice)
    (firstPast : splice.first < splice.past) (pastBound : splice.past ≤ activeCount c) :
    ∃ t, Chain (transition load) s (compactSetupTrace load c splice) t ∧
      SuccessRegisters load c t splice.first (activeCount c+splice.first+1 - splice.past) splice.interval ∧
      bytes c t = compactBytes (bytes c s) (RangesRemove.slotAddress c.list.toNat (splice.first+1))
        (RangesRemove.slotAddress c.list.toNat splice.past) (RangesRemove.slotAddress c.list.toNat (activeCount c)) := by
  let dst := splice.first+1
  let src := splice.past
  let u := advance load s 186 4 .a7 (slotPtr c dst)
  have step186 : transition load s (siteObs load 186 4) u := by
    have fetched := step_addi input.1 input.2 regs.live (by decide +kernel : 186 ∈ offsets) regs.pc 16
      (.Regidx 14) .a7 (slotPtr c splice.first) rfl (stage_read _ _ _ _ .a4 _ regs.first)
    change transition load s (siteObs load 186 4) (advance load s 186 4 .a7 (slotPtr c splice.first + 16#64))
      at fetched
    rw [slot_advance] at fetched
    exact fetched
  have uLive : Tracked c u := advance_live regs.live 186 4 .a7 _
  let taken := branchCond (slotPtr c dst) (slotPtr c src) .BEQ
  let v := branchState load u 190 4 226 taken
  have uSrc : ScratchGPR.get u .a6 = some (slotPtr c src) :=
    (advance_other _ _ _ _ _ _ _ (by decide)).trans regs.source
  have step190 : transition load u (siteObs load 190 4) v :=
    step_branch input.1 input.2 uLive (by decide +kernel) (advance_pc _ _ _ _ _ _)
      36 .a7 .a6 (slotPtr c dst) (slotPtr c src) .BEQ (by simp) rfl (advance_reg _ _ _ _ _ _)
      uSrc (by decide) (by decide)
  have vLive : Tracked c v := branch_live (load := load) uLive 190 4 226 taken
  have vRegs (r : ScratchGPR) (nr : r ≠ .a7) : ScratchGPR.get v r = ScratchGPR.get s r :=
    (branch_reg _ _ _ _ _ _ _).trans (advance_other _ _ _ _ _ _ _ nr)
  have vBytes : bytes c v = bytes c s := by
    dsimp only [v, u]
    rw [branch_bytes, advance_data]
  have preserving (t : RAMMachine) (live : Tracked c t) (pc : t.regs.get? .PC = some (atOffset load.actualEntry 226))
      (keep : ∀ r : ScratchGPR, r ≠ .a6 → r ≠ .a7 → r ≠ .t0 → ScratchGPR.get t r = ScratchGPR.get v r) :
        SuccessRegisters load c t splice.first (activeCount c+splice.first+1 - splice.past) splice.interval := by
    refine ⟨live, pc, ?_, ?_, ?_, ?_, ?_⟩
    · exact (keep .a0 (by decide) (by decide) (by decide)).trans ((vRegs .a0 (by decide)).trans regs.list)
    · exact (keep .a1 (by decide) (by decide) (by decide)).trans ((vRegs .a1 (by decide)).trans regs.start)
    · exact (keep .a2 (by decide) (by decide) (by decide)).trans ((vRegs .a2 (by decide)).trans regs.stop)
    · exact (keep .a3 (by decide) (by decide) (by decide)).trans ((vRegs .a3 (by decide)).trans regs.count)
    · exact (keep .a4 (by decide) (by decide) (by decide)).trans ((vRegs .a4 (by decide)).trans regs.first)
  have dstBound : dst ≤ activeCount c := by dsimp only [dst]; omega
  by_cases same : dst = src
  · have flag : taken = true := by simp [taken, branchCond, same]
    have vPc : v.regs.get? .PC = some (atOffset load.actualEntry 226) := by
      have h := branch_pc load u 190 4 226 taken
      rw [show (if taken then 226 else 190+4) = 226 by rw [flag]; rfl] at h
      exact h
    refine ⟨v, ?_, preserving v vLive vPc (fun _ _ _ _ => rfl), ?_⟩
    · have h : splice.first+1 = splice.past := same
      simp only [compactSetupTrace, if_pos h, List.append_nil]
      exact .next step186 (.next step190 (.nil _))
    · rw [vBytes]
      change bytes c s = compactBytes (bytes c s) (RangesRemove.slotAddress c.list.toNat dst)
        (RangesRemove.slotAddress c.list.toNat src) _
      rw [← same]
      have shape : RangesRemove.slotAddress c.list.toNat (activeCount c) =
          RangesRemove.slotAddress c.list.toNat dst + 16 * (activeCount c - dst) := by
        dsimp only [RangesRemove.slotAddress]
        omega
      rw [shape, compact_same_cursor]
  · have ne := slot_distinct c dst src dstBound pastBound same
    have flag : taken = false := beq_eq_false_iff_ne.mpr ne
    have vPc : v.regs.get? .PC = some (atOffset load.actualEntry 194) := by
      have h := branch_pc load u 190 4 226 taken
      rw [show (if taken then 226 else 190+4) = 194 by rw [flag]; rfl] at h
      exact h
    have vReady : CompactRegisters load c v src dst 194 :=
      ⟨vLive, vPc, (vRegs .a5 (by decide)).trans regs.past,
        (branch_reg _ _ _ _ _ _ _).trans uSrc,
        (branch_reg _ _ _ _ _ _ _).trans (advance_reg _ _ _ _ _ _)⟩
    obtain ⟨t, copies, live, pc, keep, out⟩ := compact_loop load c v src dst (activeCount c - dst) input valid
      vReady (by omega) (by dsimp only [dst, src] at *; omega) pastBound
    refine ⟨t, ?_, preserving t live pc keep, out.trans ?_⟩
    · have h : splice.first+1 ≠ splice.past := same
      simp only [compactSetupTrace, if_neg h]
      exact .next step186 (.next step190 copies)
    · rw [vBytes]

def spliceTrace (load : Load .linuxRV) (c : Invocation) (splice : Splice) : List Obs :=
  compactSetupTrace load c splice ++ successTrace load c splice.first

set_option maxHeartbeats 4000000 in
theorem splice_complete (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (splice : Splice)
    (input : Entered registered load c) (valid : validRequest c) (regs : SpliceRegisters load c s splice)
    (firstPast : splice.first < splice.past) (pastBound : splice.past ≤ activeCount c) :
    ∃ t, Chain (transition load) s (spliceTrace load c splice) t ∧ registered.complete load c t ∧
      TrackedABI load c t ∧ registered.status t = 0 ∧ (t.regs.get? .x10).isSome ∧
      bytes c t = splice.byteAfter (bytes c s) c.list.toNat (activeCount c) := by
  obtain ⟨u, compaction, ready, uBytes⟩ :=
    compact_setup load c s splice input valid regs firstPast pastBound
  have inside : splice.first < (requestWord c 16).toNat := by have h := valid.2.1; omega
  obtain ⟨t, finish, done, abi, statusEq, present, out⟩ :=
    finish_success load c u input valid _ _ _ ready inside
  refine ⟨t, chain_join compaction finish, done, abi, statusEq, present, ?_⟩
  rw [out, uBytes, byteAfter_compact _ _ _ _ ⟨firstPast, pastBound⟩]
  let slot := RangesRemove.slotAddress c.list.toNat splice.first
  funext q
  unfold writeWord compactBytes
  by_cases head : q = c.list.toNat
  · simp only [if_pos head]
  · rw [if_neg head, if_neg head]
    by_cases hi : slot+8 ≤ q ∧ q < slot+16
    · have lo : ¬ (slot ≤ q ∧ q < slot+8) := by omega
      rw [if_pos hi, if_neg lo, if_pos hi, show q - (slot+8) = q - slot - 8 by omega]
    · rw [if_neg hi, if_neg hi]

end Quic.RangesAdd.RISCV64
