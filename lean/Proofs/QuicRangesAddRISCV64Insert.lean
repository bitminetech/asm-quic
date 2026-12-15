import Proofs.QuicRangesAddRISCV64Shift
import Proofs.QuicRangesAddReference

noncomputable section

namespace Quic.RangesAdd.RISCV64

open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Obs Chain)

attribute [local irreducible] bytes listBytes

def insertSetupTrace (load : Load .linuxRV) : List Obs :=
  [siteObs load 110 4, siteObs load 114 2, siteObs load 116 2]

set_option maxHeartbeats 4000000 in
theorem insert_setup (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (i : Nat)
    (input : Entered registered load c) (sel : ScanSelected load c s i 110)
    (room : activeCount c < (requestWord c 16).toNat) :
    ∃ t, Chain (transition load) s (insertSetupTrace load) t ∧
      ShiftRegisters load c t i (activeCount c) ∧
      ScratchGPR.get t .a0 = some c.list ∧
      ScratchGPR.get t .a1 = some (requestWord c 0) ∧
      ScratchGPR.get t .a2 = some (requestWord c 8) ∧
      ScratchGPR.get t .a3 = some (BitVec.ofNat 64 (activeCount c+1)) ∧ bytes c t = bytes c c.state := by
  let count := BitVec.ofNat 64 (activeCount c)
  let cap := requestWord c 16
  let taken := branchCond count cap .BEQ
  have ne : count ≠ cap := by
    intro same
    have nats := congrArg BitVec.toNat same
    have lim := cap.isLt
    simp only [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : activeCount c < 2^64)] at nats
    exact (Nat.ne_of_lt room) nats
  have flag : taken = false := beq_eq_false_iff_ne.mpr ne
  let u := branchState load s 110 4 142 taken
  have step110 : transition load s (siteObs load 110 4) u :=
    step_branch input.1 input.2 sel.live (by decide +kernel) sel.pc 32 .a3 .a6 count cap .BEQ
      (by simp) rfl (sel.regs .a3 (by decide)) (sel.regs .a6 (by decide)) (by decide) (by decide)
  have uPc : u.regs.get? .PC = some (atOffset load.actualEntry 114) := by
    have h := branch_pc load s 110 4 142 taken
    rw [show (if taken then 142 else 110+4) = 114 by rw [flag]; rfl] at h
    exact h
  have uLive : stable c u := branch_live (load := load) sel.live 110 4 142 taken
  have uCount : ScratchGPR.get u .a3 = some count :=
    (branch_reg _ _ _ _ _ _ _).trans (sel.regs .a3 (by decide))
  let newCount := BitVec.ofNat 64 (activeCount c+1)
  let v := advance load u 114 2 .a3 newCount
  have step114 : transition load u (siteObs load 114 2) v := by
    have fetched := step_addi input.1 input.2 uLive (by decide +kernel : 114 ∈ offsets) uPc 1
      (.Regidx 13) .a3 count rfl (stage_read _ _ _ _ .a3 _ uCount)
    change transition load u (siteObs load 114 2) (advance load u 114 2 .a3 (count + BitVec.ofNat 64 1))
      at fetched
    rw [show count + BitVec.ofNat 64 1 = newCount from (BitVec.ofNat_add _ _).symm] at fetched
    exact fetched
  have vLive : stable c v := advance_live uLive 114 2 .a3 newCount
  have vPast : ScratchGPR.get v .a5 = some (slotPtr c (activeCount c)) :=
    (advance_other _ _ _ _ _ _ _ (by decide)).trans
      ((branch_reg _ _ _ _ _ _ _).trans (sel.regs .a5 (by decide)))
  let t := advance load v 116 2 .a6 (slotPtr c (activeCount c))
  have step116 : transition load v (siteObs load 116 2) t := by
    have fetched := step_add input.1 input.2 vLive (by decide +kernel : 116 ∈ offsets)
      (advance_pc load u 114 2 .a3 newCount) (.Regidx 0) (.Regidx 15) .a6 0
      (slotPtr c (activeCount c)) rfl (by rfl) (stage_read _ _ _ _ .a5 _ vPast)
    change transition load v (siteObs load 116 2)
      (advance load v 116 2 .a6 (0#64 + slotPtr c (activeCount c))) at fetched
    rw [BitVec.zero_add] at fetched
    exact fetched
  have preserved (r : ScratchGPR) (not3 : r ≠ .a3) (not6 : r ≠ .a6) :
      ScratchGPR.get t r = ScratchGPR.get s r := by
    dsimp only [t, v, u]
    rw [advance_other _ _ _ _ _ _ _ not6, advance_other _ _ _ _ _ _ _ not3, branch_reg]
  refine ⟨t, .next step110 (.next step114 (.next step116 (.nil _))),
    ⟨advance_live vLive 116 2 .a6 _, advance_pc _ _ _ _ _ _,
      (preserved .a4 (by decide) (by decide)).trans (sel.regs .a4 (by decide)),
      advance_reg _ _ _ _ _ _⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact (preserved .a0 (by decide) (by decide)).trans (sel.regs .a0 (by decide))
  · exact (preserved .a1 (by decide) (by decide)).trans (sel.regs .a1 (by decide))
  · exact (preserved .a2 (by decide) (by decide)).trans (sel.regs .a2 (by decide))
  · exact (advance_other _ _ _ _ _ _ _ (by decide)).trans (advance_reg _ _ _ _ _ _)
  · dsimp only [t, v, u]
    rw [advance_data, advance_data, branch_bytes, sel.memory]


def insertTrace (load : Load .linuxRV) (c : Invocation) (i : Nat) : List Obs :=
  insertSetupTrace load ++ shiftTrace load c i (activeCount c - i) ++ successTrace load c i

set_option maxHeartbeats 4000000 in
theorem insert_complete (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (i : Nat)
    (input : Entered registered load c) (valid : validRequest c) (sel : ScanSelected load c s i 110)
    (room : activeCount c < (requestWord c 16).toNat) (index : i ≤ activeCount c)
    (front rest : List Interval) (split : active (bytes c c.state) c.list.toNat = front ++ rest)
    (indexEq : front.length = i)
    (earlier : ∀ r ∈ front, r.stop < requestWord c 0)
    (gap : ∀ r, rest.head? = some r → ¬ r.stop < requestWord c 0 ∧ requestWord c 8 < r.start) :
    ∃ t, Chain (transition load) s (insertTrace load c i) t ∧ registered.complete load c t ∧
      registered.abi load c t ∧ (t.regs.get? .x10).isSome ∧
      (UInt64.ofBitVec (registered.status t), bytes c t) = reference (bytes c c.state) c.list.toNat c.request.toNat := by
  let incoming : Interval := ⟨requestWord c 0, requestWord c 8⟩
  obtain ⟨u, setup, uRegs, uList, uStart, uStop, uCount, uBytes⟩ := insert_setup load c s i input sel room
  have sum : i + (activeCount c - i) = activeCount c := by omega
  have uReady : ShiftRegisters load c u i (i + (activeCount c - i)) := by rw [sum]; exact uRegs
  obtain ⟨v, shift, vLive, vPc, vRegs, vBytes⟩ :=
    shift_loop load c u i (activeCount c - i) input valid uReady (by rw [sum]; exact Nat.le_refl _) (by rw [sum]; exact room)
  have known : SuccessRegisters load c v i (activeCount c+1) incoming := by
    refine ⟨vLive, vPc, (vRegs .a0 (by decide) (by decide) (by decide)).trans uList,
      (vRegs .a1 (by decide) (by decide) (by decide)).trans uStart,
      (vRegs .a2 (by decide) (by decide) (by decide)).trans uStop,
      (vRegs .a3 (by decide) (by decide) (by decide)).trans uCount, ?_⟩
    exact (vRegs .a4 (by decide) (by decide) (by decide)).trans uRegs.firstReg
  obtain ⟨t, finish, done, abi, statusEq, present, out⟩ :=
    finish_success load c v input valid i (activeCount c+1) incoming known (by omega)
  refine ⟨t, chain_join (chain_join setup shift) finish, done, abi, present, ?_⟩
  rw [statusEq]
  have ordered : ¬ (requestAt (bytes c c.state) c.request.toNat).incoming.stop <
      (requestAt (bytes c c.state) c.request.toNat).incoming.start := by
    exact Nat.not_lt_of_ge valid.2.2
  have ref := reference_insert (bytes c c.state) c.list.toNat c.request.toNat valid.1 room ordered
    front rest split earlier gap
  rw [indexEq] at ref
  rw [ref, out, vBytes, uBytes, sum]
  apply congrArg (Prod.mk 0)
  funext q
  let slot := RangesRemove.slotAddress c.list.toNat i
  have next : RangesRemove.slotAddress c.list.toNat (activeCount c+1) =
      RangesRemove.slotAddress c.list.toNat (activeCount c) + 16 := by
    simp only [RangesRemove.slotAddress]
    omega
  change (if q = c.list.toNat then UInt8.ofNat (activeCount c+1) else
    writeWord (writeWord (shiftBytes (bytes c c.state) slot
      (RangesRemove.slotAddress c.list.toNat (activeCount c))) slot incoming.start)
      (slot+8) incoming.stop q) =
    (if q = c.list.toNat then UInt8.ofNat (activeCount c+1)
      else if slot ≤ q ∧ q < slot+8 then
        (EthLib.Base.ByteOrder.toLE 8 incoming.start.toNat).getD (q - slot) 0
      else if slot+8 ≤ q ∧ q < slot+16 then
        (EthLib.Base.ByteOrder.toLE 8 incoming.stop.toNat).getD (q - slot - 8) 0
      else if slot+16 ≤ q ∧ q < RangesRemove.slotAddress c.list.toNat (activeCount c+1)
        then bytes c c.state (q - 16) else bytes c c.state q)
  rw [next]
  unfold writeWord shiftBytes
  by_cases head : q = c.list.toNat
  · simp only [if_pos head]
  · rw [if_neg head, if_neg head]
    by_cases hi : slot+8 ≤ q ∧ q < slot+16
    · have lo : ¬ (slot ≤ q ∧ q < slot+8) := by omega
      rw [if_pos hi, if_neg lo, if_pos hi]
      rw [show q - (slot+8) = q - slot - 8 by omega]

    · rw [if_neg hi, if_neg hi]


def rejectAckTrace (load : Load .linuxRV) : List Obs :=
  [siteObs load 110 4, siteObs load 142 2, siteObs load 144 4, siteObs load 242 2, siteObs load 244 2]

set_option maxHeartbeats 4000000 in
theorem reject_ack_complete (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (i : Nat)
    (input : Entered registered load c) (valid : validRequest c) (sel : ScanSelected load c s i 110)
    (full : activeCount c = 6) (cap : requestWord c 16 = 6)
    (front rest : List Interval) (split : active (bytes c c.state) c.list.toNat = front ++ rest)
    (earlier : ∀ r ∈ front, r.stop < requestWord c 0)
    (gap : ∀ r, rest.head? = some r → ¬ r.stop < requestWord c 0 ∧ requestWord c 8 < r.start) :
    ∃ t, Chain (transition load) s (rejectAckTrace load) t ∧ registered.complete load c t ∧
      registered.abi load c t ∧ (t.regs.get? .x10).isSome ∧
      (UInt64.ofBitVec (registered.status t), bytes c t) = reference (bytes c c.state) c.list.toNat c.request.toNat := by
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
  have vCap : ScratchGPR.get v .a6 = some capWord :=
    (advance_other _ _ _ _ _ _ _ (by decide)).trans
      ((branch_reg _ _ _ _ _ _ _).trans (sel.regs .a6 (by decide)))
  let reject := branchCond capWord 4 .BNE
  let w := branchState load v 144 4 242 reject
  have step144 : transition load v (siteObs load 144 4) w :=
    step_branch input.1 input.2 vLive (by decide +kernel) (advance_pc _ _ _ _ _ _)
      98 .a6 .a7 capWord 4 .BNE (by simp) rfl vCap (advance_reg _ _ _ _ _ _) (by decide) (by decide)
  have rejectFlag : reject = true := by
    change (!(capWord == 4)) = true
    rw [show capWord = 6#64 from cap]
    rfl
  have wPc : w.regs.get? .PC = some (atOffset load.actualEntry 242) := by
    have h := branch_pc load v 144 4 242 reject
    rw [show (if reject then 242 else 144+4) = 242 by rw [rejectFlag]; rfl] at h
    exact h
  obtain ⟨t, tail, done, abi, statusEq, out⟩ := finish_ack_reject load c w input
    (branch_live (load := load) vLive 144 4 242 reject) wPc
  refine ⟨t, .next step110 (.next step142 (.next step144 tail)), done, abi, status_present statusEq (by decide), ?_⟩
  have ref := reference_full_ack_gap (bytes c c.state) c.list.toNat c.request.toNat full
    (show (requestWord c 16).toNat = 6 by rw [cap]; rfl)
    (Nat.not_lt_of_ge valid.2.2) front rest split earlier gap
  rw [ref, statusEq, out]
  dsimp only [w, v, u]
  rw [branch_bytes, advance_data, branch_bytes, sel.memory]
  rfl


end Quic.RangesAdd.RISCV64
