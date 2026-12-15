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
  live : Tracked c s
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
  have uLive : Tracked c u := branch_live (load := load) sel.live 110 4 142 taken
  let v := advance load u 142 2 .a7 4
  have step142 : transition load u (siteObs load 142 2) v :=
    step_addi input.1 input.2 uLive (by decide +kernel) uPc 4 (.Regidx 0) .a7 0 rfl (read_zero _)
  have vLive : Tracked c v := advance_live uLive 142 2 .a7 4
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
  have wLive : Tracked c w := branch_live (load := load) vLive 144 4 242 reject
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
  have xLive : Tracked c x := branch_live (load := load) wLive 148 4 154 skip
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


def lossEndpointTrace (load : Load .linuxRV) (c : Invocation) : List Obs :=
  [siteObs load 154 4 [⟨.read, slotPtr c 3, 8⟩]] ++
    chooseTrace load 158 (decide ((incoming c).start ≤ (row c 3).start)) ++
    [siteObs load 164 4 [⟨.read, slotPtr c 3 + 8#64, 8⟩]] ++
    chooseTrace load 168 (decide ((row c 3).stop ≤ (incoming c).stop))

set_option maxHeartbeats 4000000 in
theorem loss_endpoints (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (i : Nat)
    (input : Entered registered load c) (valid : validRequest c) (full : activeCount c = 4)
    (regs : LossRegisters load c s i 154 (incoming c)) :
    ∃ t, Chain (transition load) s (lossEndpointTrace load c) t ∧
      LossRegisters load c t i 174 (hull (incoming c) (row c 3)) := by
  have inside : 3 < (requestWord c 16).toNat := by have h := valid.2.1; omega
  have loLoc : slotPtr c 4 + (-16 : BitVec 12).signExtend 64 = slotPtr c 3 + BitVec.ofNat 64 0 := by
    change slotPtr c 4 + (-16 : Address) = slotPtr c 3 + 0#64
    rw [← (slot_advance c 3 : slotPtr c 3 + 16#64 = slotPtr c 4), BitVec.add_assoc]
    rfl
  have hiLoc : slotPtr c 4 + (-8 : BitVec 12).signExtend 64 = slotPtr c 3 + BitVec.ofNat 64 8 := by
    change slotPtr c 4 + (-8 : Address) = slotPtr c 3 + 8#64
    rw [← (slot_advance c 3 : slotPtr c 3 + 16#64 = slotPtr c 4), BitVec.add_assoc]
    rfl
  let u := advance load s 154 4 .a7 (row c 3).start
  have step154 : transition load s (siteObs load 154 4 [⟨.read, slotPtr c 3, 8⟩]) u := by
    have fetched := read_slot_word input regs.live valid (by decide +kernel : 154 ∈ offsets) regs.pc
      (-16) .a5 .a7 (slotPtr c 4) 3 0 rfl regs.past loLoc inside (.inl rfl)
    rw [regs.memory, BitVec.add_zero] at fetched
    exact fetched
  have uLive : Tracked c u := advance_live regs.live 154 4 .a7 _
  have uOld : ScratchGPR.get u .a1 = some (incoming c).start :=
    (advance_other _ _ _ _ _ _ _ (by decide)).trans regs.start
  have uRow : ScratchGPR.get u .a7 = some (row c 3).start := advance_reg _ _ _ _ _ _
  obtain ⟨v, lo, vLive, vPc, vStart, vRegs, vBytes⟩ :=
    choose_endpoint load c u 158 input uLive (advance_pc _ _ _ _ _ _) .a7 .a1 .a7 .a1
      (row c 3).start (incoming c).start (incoming c).start (row c 3).start
      (by decide +kernel) (by decide +kernel) rfl rfl uRow uOld uOld uRow (by decide) (by decide)
  have vPreserved (r : ScratchGPR) (n1 : r ≠ .a1) (n7 : r ≠ .a7) :
      ScratchGPR.get v r = ScratchGPR.get s r :=
    (vRegs r n1).trans (advance_other _ _ _ _ _ _ _ n7)
  have vMem : bytes c v = bytes c c.state := by
    rw [vBytes]
    dsimp only [u]
    rw [advance_data, regs.memory]
  let w := advance load v 164 4 .t0 (row c 3).stop
  have step164 : transition load v (siteObs load 164 4 [⟨.read, slotPtr c 3 + 8#64, 8⟩]) w := by
    have fetched := read_slot_word input vLive valid (by decide +kernel : 164 ∈ offsets) vPc
      (-8) .a5 .t0 (slotPtr c 4) 3 8 rfl ((vPreserved .a5 (by decide) (by decide)).trans regs.past)
      hiLoc inside (.inr rfl)
    rw [vMem] at fetched
    exact fetched
  have wLive : Tracked c w := advance_live vLive 164 4 .t0 _
  have wOld : ScratchGPR.get w .a2 = some (incoming c).stop :=
    (advance_other _ _ _ _ _ _ _ (by decide)).trans ((vPreserved .a2 (by decide) (by decide)).trans regs.stop)
  have wRow : ScratchGPR.get w .t0 = some (row c 3).stop := advance_reg _ _ _ _ _ _
  obtain ⟨t, hi, tLive, tPc, tStop, tRegs, tBytes⟩ :=
    choose_endpoint load c w 168 input wLive (advance_pc _ _ _ _ _ _) .a2 .t0 .t0 .a2
      (incoming c).stop (row c 3).stop (incoming c).stop (row c 3).stop
      (by decide +kernel) (by decide +kernel) rfl rfl wOld wRow wOld wRow (by decide) (by decide)
  have preserved (r : ScratchGPR) (n1 : r ≠ .a1) (n2 : r ≠ .a2) (n7 : r ≠ .a7) (nt : r ≠ .t0) :
      ScratchGPR.get t r = ScratchGPR.get s r :=
    (tRegs r n2).trans ((advance_other _ _ _ _ _ _ _ nt).trans (vPreserved r n1 n7))
  refine ⟨t, ?_, ⟨tLive, tPc, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [lossEndpointTrace, List.append_assoc] using
      (chain_join (Chain.next step154 lo) (Chain.next step164 hi))
  · exact (preserved .a0 (by decide) (by decide) (by decide) (by decide)).trans regs.list
  · simp only [hull, BitVec.le_def]
    exact (tRegs .a1 (by decide)).trans
      ((advance_other load v 164 4 .t0 .a1 (row c 3).stop (by decide)).trans vStart)
  · rw [tStop, max_endpoint]
    simp only [hull, BitVec.le_def]
  · exact (preserved .a4 (by decide) (by decide) (by decide) (by decide)).trans regs.firstReg
  · exact (preserved .a5 (by decide) (by decide) (by decide) (by decide)).trans regs.past
  · rw [tBytes]
    dsimp only [w]
    rw [advance_data, vMem]


def lossCountTrace (load : Load .linuxRV) : List Obs :=
  [siteObs load 174 4, siteObs load 178 2, siteObs load 180 2, siteObs load 182 2, siteObs load 184 2]

set_option maxHeartbeats 5000000 in
theorem loss_count (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (i : Nat)
    (input : Entered registered load c) (full : activeCount c = 4)
    (regs : LossRegisters load c s (min i 3) 174 (hull (incoming c) (row c 3))) :
    ∃ t, Chain (transition load) s (lossCountTrace load) t ∧
      SpliceRegisters load c t (lossSplice c i) ∧ bytes c t = bytes c c.state := by
  let f := min i 3
  let p := slotPtr c f - 8#64
  let u := advance load s 174 4 .a3 p
  have step174 : transition load s (siteObs load 174 4) u := by
    have fetched := step_addi input.1 input.2 regs.live (by decide +kernel : 174 ∈ offsets) regs.pc
      (-8) (.Regidx 14) .a3 (slotPtr c f) rfl (stage_read _ _ _ _ .a4 _ regs.firstReg)
    change transition load s (siteObs load 174 4) (advance load s 174 4 .a3 (slotPtr c f + (-8 : Address)))
      at fetched
    rw [← BitVec.sub_eq_add_neg] at fetched
    exact fetched
  have uLive : Tracked c u := advance_live regs.live 174 4 .a3 _
  let displacement := BitVec.ofNat 64 (16*f)
  let v := advance load u 178 2 .a3 displacement
  have step178 : transition load u (siteObs load 178 2) v := by
    have ptr : ScratchGPR.get u .a3 = some p := advance_reg _ _ _ _ _ _
    have list : ScratchGPR.get u .a0 = some c.list :=
      (advance_other _ _ _ _ _ _ _ (by decide)).trans regs.list
    have fetched := step_sub input.1 input.2 uLive (by decide +kernel : 178 ∈ offsets)
      (advance_pc load s 174 4 .a3 p) (.Regidx 13) (.Regidx 10) .a3 p c.list rfl
      (stage_read _ _ _ _ .a3 _ ptr) (stage_read _ _ _ _ .a0 _ list)
    have diff : p - c.list = displacement := by
      dsimp only [p, displacement, slotPtr]
      rw [BitVec.ofNat_add]
      change c.list + (8#64 + BitVec.ofNat 64 (16*f)) - 8#64 - c.list = _
      bv_omega
    rw [diff] at fetched
    exact fetched
  have vLive : Tracked c v := advance_live uLive 178 2 .a3 _
  let w := advance load v 180 2 .a3 (BitVec.ofNat 64 f)
  have step180 : transition load v (siteObs load 180 2) w := by
    have cur : ScratchGPR.get v .a3 = some displacement := advance_reg _ _ _ _ _ _
    have fetched := step_srli input.1 input.2 vLive (by decide +kernel : 180 ∈ offsets)
      (advance_pc load u 178 2 .a3 displacement) 4 (.Regidx 13) .a3 displacement rfl
      (stage_read _ _ _ _ .a3 _ cur)
    change transition load v (siteObs load 180 2) (advance load v 180 2 .a3 (displacement >>> (4 : Nat)))
      at fetched
    have shr : displacement >>> (4 : Nat) = BitVec.ofNat 64 f := by
      apply BitVec.eq_of_toNat_eq
      have small : f ≤ 3 := Nat.min_le_right _ _
      simp only [displacement, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 16*f < 2^64), Nat.mod_eq_of_lt (by omega : f < 2^64)]
      omega
    rw [shr] at fetched
    exact fetched
  have wLive : Tracked c w := advance_live vLive 180 2 .a3 _
  let x := advance load w 182 2 .a3 (BitVec.ofNat 64 (f+1))
  have step182 : transition load w (siteObs load 182 2) x := by
    have cur : ScratchGPR.get w .a3 = some (BitVec.ofNat 64 f) := advance_reg _ _ _ _ _ _
    have fetched := step_addi input.1 input.2 wLive (by decide +kernel : 182 ∈ offsets)
      (advance_pc load v 180 2 .a3 (BitVec.ofNat 64 f)) 1 (.Regidx 13) .a3 (BitVec.ofNat 64 f) rfl
      (stage_read _ _ _ _ .a3 _ cur)
    change transition load w (siteObs load 182 2)
      (advance load w 182 2 .a3 (BitVec.ofNat 64 f + BitVec.ofNat 64 1)) at fetched
    rw [← BitVec.ofNat_add] at fetched
    exact fetched
  have xLive : Tracked c x := advance_live wLive 182 2 .a3 _
  have xRegs (r : ScratchGPR) (nr : r ≠ .a3) : ScratchGPR.get x r = ScratchGPR.get s r := by
    dsimp only [x, w, v, u]
    rw [advance_other _ _ _ _ _ _ _ nr, advance_other _ _ _ _ _ _ _ nr,
      advance_other _ _ _ _ _ _ _ nr, advance_other _ _ _ _ _ _ _ nr]
  let t := advance load x 184 2 .a6 (slotPtr c 4)
  have step184 : transition load x (siteObs load 184 2) t := by
    have past := (xRegs .a5 (by decide)).trans regs.past
    have fetched := step_add input.1 input.2 xLive (by decide +kernel : 184 ∈ offsets)
      (advance_pc load w 182 2 .a3 _) (.Regidx 0) (.Regidx 15) .a6 0 (slotPtr c 4)
      rfl (read_zero _) (stage_read _ _ _ _ .a5 _ past)
    change transition load x (siteObs load 184 2) (advance load x 184 2 .a6 (0#64 + slotPtr c 4))
      at fetched
    rw [BitVec.zero_add] at fetched
    exact fetched
  have keep (r : ScratchGPR) (n3 : r ≠ .a3) (n6 : r ≠ .a6) : ScratchGPR.get t r = ScratchGPR.get s r :=
    (advance_other _ _ _ _ _ _ _ n6).trans (xRegs r n3)
  refine ⟨t, .next step174 (.next step178 (.next step180 (.next step182 (.next step184 (.nil _))))),
    ⟨advance_live xLive 184 2 .a6 _, advance_pc _ _ _ _ _ _,
    (keep .a0 (by decide) (by decide)).trans regs.list,
    (keep .a1 (by decide) (by decide)).trans regs.start,
    (keep .a2 (by decide) (by decide)).trans regs.stop, ?_,
    (keep .a4 (by decide) (by decide)).trans regs.firstReg, ?_, advance_reg _ _ _ _ _ _⟩, ?_⟩
  · change ScratchGPR.get t .a3 = some (BitVec.ofNat 64 (activeCount c + f + 1 - 4))
    rw [show activeCount c + f + 1 - 4 = f+1 by omega]
    exact (advance_other _ _ _ _ _ _ _ (by decide)).trans (advance_reg _ _ _ _ _ _)
  · rw [full]
    exact (keep .a5 (by decide) (by decide)).trans regs.past
  · dsimp only [t, x, w, v, u]
    rw [advance_data, advance_data, advance_data, advance_data, advance_data, regs.memory]


def lossTrace (load : Load .linuxRV) (c : Invocation) (i : Nat) : List Obs :=
  lossDispatchTrace load i ++ lossEndpointTrace load c ++ lossCountTrace load ++ spliceTrace load c (lossSplice c i)

set_option maxHeartbeats 4000000 in
theorem loss_complete (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (i : Nat)
    (input : Entered registered load c) (valid : validRequest c) (sel : ScanSelected load c s i 110)
    (full : activeCount c = 4) (cap : requestWord c 16 = 4) (bound : i ≤ 4)
    (front rest : List Interval) (split : active (bytes c c.state) c.list.toNat = front ++ rest)
    (indexEq : front.length = i)
    (earlier : ∀ r ∈ front, r.stop < requestWord c 0)
    (gap : ∀ r, rest.head? = some r → ¬ r.stop < requestWord c 0 ∧ requestWord c 8 < r.start) :
    ∃ t, Chain (transition load) s (lossTrace load c i) t ∧ registered.complete load c t ∧
      TrackedABI load c t ∧ (t.regs.get? .x10).isSome ∧
      (UInt64.ofBitVec (registered.status t), bytes c t) = reference (bytes c c.state) c.list.toNat c.request.toNat := by
  obtain ⟨u, dispatch, uRegs⟩ := loss_dispatch load c s i input sel full cap bound
  obtain ⟨v, span, vRegs⟩ := loss_endpoints load c u (min i 3) input valid full uRegs
  obtain ⟨w, count, wRegs, wBytes⟩ := loss_count load c v i input full vRegs
  have firstPast : (lossSplice c i).first < (lossSplice c i).past := by
    change min i 3 < 4
    omega
  have pastBound : (lossSplice c i).past ≤ activeCount c := by change 4 ≤ activeCount c; omega
  obtain ⟨t, tail, done, abi, statusEq, present, out⟩ :=
    splice_complete load c w (lossSplice c i) input valid wRegs firstPast pastBound
  refine ⟨t, chain_join (chain_join (chain_join dispatch span) count) tail, done, abi, present, ?_⟩
  have last : (active (bytes c c.state) c.list.toNat).getLast? = some (row c 3) := by
    unfold active
    change ((List.range (activeCount c)).map
      (fun i => entryAt (bytes c c.state) (RangesRemove.slotAddress c.list.toNat i))).getLast? = _
    rw [full]
    rfl
  have capNat : (requestWord c 16).toNat = 4 := by rw [cap]; rfl
  have ref := reference_full_loss_gap (bytes c c.state) c.list.toNat c.request.toNat full capNat
    (Nat.not_lt_of_ge valid.2.2) front rest split earlier gap (row c 3) last
  rw [indexEq] at ref
  rw [ref, statusEq, out, wBytes, full]
  rfl

end Quic.RangesAdd.RISCV64
