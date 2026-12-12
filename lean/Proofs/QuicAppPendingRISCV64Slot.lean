import Proofs.QuicAppPendingRISCV64Body

noncomputable section
namespace Quic.AppPending.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

variable {allow : ReadPolicy}

/-- The checked per-slot decision preserves the successor index in x5 and
the current slot address in x6, including early exits. -/
structure SlotFrame (s t : RAMMachine) : Prop where
  scan : ScanRegs s t
  next : t.regs.get? .x5 = s.regs.get? .x5
  slot : t.regs.get? .x6 = s.regs.get? .x6

theorem SlotFrame.refl (s : RAMMachine) : SlotFrame s s := ⟨ScanRegs.refl s, rfl, rfl⟩

theorem SlotFrame.trans {s t u : RAMMachine} (first : SlotFrame s t) (last : SlotFrame t u) :
    SlotFrame s u := ⟨first.scan.trans last.scan, last.next.trans first.next, last.slot.trans first.slot⟩

structure SlotPath (allow : ReadPolicy) (footprint : Nat → Prop) (base : Address) (entry start : RAMMachine)
    (steps off : Nat) (finish : RAMMachine) : Prop where
  executed : ExactSteps allow base steps start finish
  frame : BodyFrame footprint entry finish
  pc : finish.regs.get? .PC = some (address base off)
  memory : finish.mem = start.mem
  regs : SlotFrame start finish

theorem SlotPath.initial {footprint : Nat → Prop} {base : Address} {entry s : RAMMachine} {off : Nat}
    (frame : BodyFrame footprint entry s) (pc : s.regs.get? .PC = some (address base off)) :
    SlotPath allow footprint base entry s 0 off s := ⟨.done _, frame, pc, rfl, SlotFrame.refl _⟩

theorem SlotPath.append {footprint : Nat → Prop} {base : Address} {entry s t u : RAMMachine}
    {n m off target : Nat} (first : SlotPath allow footprint base entry s n off t)
    (last : SlotPath allow footprint base entry t m target u) :
    SlotPath allow footprint base entry s (n + m) target u :=
  ⟨first.executed.append last.executed, last.frame, last.pc,
    last.memory.trans first.memory, first.regs.trans last.regs⟩

private theorem slot_write {mapping : LinuxMapping} {footprint : Nat → Prop} {base : Address}
    {entry s : RAMMachine} {off : Nat} (platform : PrefixPlatform allow mapping footprint base entry)
    (frame : BodyFrame footprint entry s) (pc : s.regs.get? .PC = some (address base off))
    (site : off ∈ sites) (dest : Register) (value : RegisterType dest)
    (changed : dest = .x7 ∨ dest = .x16 ∨ dest = .x17 ∨ dest = .x31)
    (effect : (executeSite (instructionAt off)).run (staged base s off) =
      .ok (.Retire_Success ()) (put (staged base s off) dest value))
    (read : ReadAt allow base off s := by exact readAtNone rfl)
    (flow : FlowReady base off s (linearWrite base s off dest value) := by trivial) :
    SlotPath allow footprint base entry s 1 (off + instructionWidth off)
      (linearWrite base s off dest value) := by
  have scratch : ScratchRegister dest ∨ dest = .x31 := by
    rcases changed with rfl | rfl | rfl | rfl <;> simp [ScratchRegister]
  have notNext : dest ≠ .nextPC := by rcases changed with rfl | rfl | rfl | rfl <;> decide
  have notOutput : dest ≠ .x13 := by rcases changed with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨ran, retained, target⟩ := prefixLinear platform frame site pc dest value scratch notNext notOutput effect read flow
  have kept : SlotFrame s (linearWrite base s off dest value) := by
    refine ⟨scanRegs_write _ _ _ _ _ (Or.inr (Or.inr changed)), ?_, ?_⟩
    · apply linearWrite_reg _ _ _ _ _ _ (by decide) (by decide)
      rcases changed with rfl | rfl | rfl | rfl <;> decide
    · apply linearWrite_reg _ _ _ _ _ _ (by decide) (by decide)
      rcases changed with rfl | rfl | rfl | rfl <;> decide
  exact ⟨ran, retained, target, rfl, kept⟩

private theorem slot_branch {mapping : LinuxMapping} {footprint : Nat → Prop} {base : Address}
    {entry s : RAMMachine} {off target : Nat} (platform : PrefixPlatform allow mapping footprint base entry)
    (frame : BodyFrame footprint entry s) (pc : s.regs.get? .PC = some (address base off))
    (site : off ∈ sites) (targetSite : target ∈ sites)
    (imm : BitVec 13) (lhs rhs : regidx) (x y : Address) (op : bop) (take : Bool)
    (instruction : expand (instructionAt off) = .BTYPE (imm, rhs, lhs, op))
    (supported : op = .BGEU ∨ op = .BLTU ∨ op = .BEQ ∨ op = .BNE)
    (delta : BitVec.ofNat 64 off + sign_extend (m := 64) imm = BitVec.ofNat 64 target)
    (left : (rX_bits lhs).run (staged base s off) = .ok x (staged base s off))
    (right : (rX_bits rhs).run (staged base s off) = .ok y (staged base s off))
    (compared : branchCond x y op = take) :
    SlotPath allow footprint base entry s 1 (if take then target else off + instructionWidth off)
      (routed base s off target take) := by
  obtain ⟨ran, kept, dst⟩ := prefixBranch platform frame site targetSite pc
    imm lhs rhs x y op take instruction supported delta left right compared
  exact ⟨ran, kept, dst, routed_mem _ _ _ _ _, scanRegs_route _ _ _ _ _,
    routed_reg _ _ _ _ _ _ (by decide) (by decide), routed_reg _ _ _ _ _ _ (by decide) (by decide)⟩

private theorem slot_branchZero {mapping : LinuxMapping} {footprint : Nat → Prop} {base : Address}
    {entry s : RAMMachine} {off target : Nat} (platform : PrefixPlatform allow mapping footprint base entry)
    (frame : BodyFrame footprint entry s) (pc : s.regs.get? .PC = some (address base off))
    (site : off ∈ sites) (targetSite : target ∈ sites)
    (imm : BitVec 13) (src : regidx) (v : Address) (op : bop) (take : Bool)
    (instruction : expand (instructionAt off) = .BTYPE (imm, r 0, src, op))
    (supported : op = .BEQ ∨ op = .BNE)
    (delta : BitVec.ofNat 64 off + sign_extend (m := 64) imm = BitVec.ofNat 64 target)
    (source : (rX_bits src).run (staged base s off) = .ok v (staged base s off))
    (compared : branchCond v 0 op = take) :
    SlotPath allow footprint base entry s 1 (if take then target else off + instructionWidth off)
      (routed base s off target take) :=
  slot_branch platform frame pc site targetSite imm src (r 0) v 0 op take instruction
    (Or.inr (Or.inr supported)) delta source rfl compared

structure SlotReads (allow : ReadPolicy) (mapping : LinuxMapping) (footprint : Nat → Prop) (entry : RAMMachine)
    (conn slot : Address) : Prop where
  flags : ∀ s, BodyFrame footprint entry s → ReadGrant allow mapping s (slot + 48) 8
  lost : ∀ s, BodyFrame footprint entry s → ReadGrant allow mapping s (slot + 128) 1
  sent : ∀ s, BodyFrame footprint entry s → ReadGrant allow mapping s (slot + 104) 8
  written : ∀ s, BodyFrame footprint entry s → ReadGrant allow mapping s (slot + 96) 8
  limit : ∀ s, BodyFrame footprint entry s → ReadGrant allow mapping s (slot + 120) 8
  connSent : ∀ s, BodyFrame footprint entry s → ReadGrant allow mapping s (conn + 2120) 8
  connLimit : ∀ s, BodyFrame footprint entry s → ReadGrant allow mapping s (conn + 2112) 8

def slotExit (pending : Bool) : Nat := if pending then 252 else 78

def finGate (flags : Address) : Bool := flags &&& 0x30 == 0x10

/-- The shared FIN check only reports work for FIN_PENDING without FIN_SENT. -/
theorem slot_fin {mapping : LinuxMapping} {footprint : Nat → Prop} {base flags : Address}
    {entry s : RAMMachine} (platform : PrefixPlatform allow mapping footprint base entry)
    (frame : BodyFrame footprint entry s) (pc : s.regs.get? .PC = some (address base 242))
    (flagReg : s.regs.get? .x7 = some flags) :
    ∃ t, SlotPath allow footprint base entry s 3 (slotExit (finGate flags)) t := by
  let masked := flags &&& 0x30
  have maskEffect : (executeSite (instructionAt 242)).run (staged base s 242) =
      .ok (.Retire_Success ()) (put (staged base s 242) .x7 masked) := by
    change (execute_ITYPE 48 (r 7) (r 7) .ANDI).run (staged base s 242) = _
    exact andi_effect _ _ _ _ (stage_read7 flagReg) rfl
  have maskedPath := slot_write platform frame pc (by decide) .x7 masked (Or.inl rfl) maskEffect
  let u := linearWrite base s 242 .x7 masked
  have literalEffect : (executeSite (instructionAt 246)).run (staged base u 246) =
      .ok (.Retire_Success ()) (put (staged base u 246) .x16 16) := rfl
  have literalPath := slot_write platform maskedPath.frame (off := 246) maskedPath.pc
    (by decide) .x16 16 (Or.inr (Or.inl rfl)) literalEffect
  let v := linearWrite base u 246 .x16 16
  have atMasked : v.regs.get? .x7 = some masked :=
    (linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      (linearWrite_value _ _ _ _ _ (by decide))
  let skip := masked != 16
  have branchPath := slot_branch platform literalPath.frame (off := 248) (target := 78)
    literalPath.pc (by decide) (by decide) (-170) (r 7) (r 16) masked 16 .BNE skip rfl
    (Or.inr (Or.inr (Or.inr rfl))) (by decide) (stage_read7 atMasked)
    (stage_read16 (linearWrite_value _ _ _ _ _ (by decide))) rfl
  have result := (maskedPath.append literalPath).append branchPath
  refine ⟨routed base v 248 78 skip, ?_⟩
  by_cases sent : masked = 16
  · have notSkipped : skip = false := bne_eq_false_iff_eq.mpr sent
    have wanted : finGate flags = true := beq_iff_eq.mpr sent
    simpa only [notSkipped, wanted, slotExit, if_true, Bool.false_eq_true, if_false] using result
  · have skipped : skip = true := bne_iff_ne.mpr sent
    have unwanted : finGate flags = false := beq_eq_false_iff_ne.mpr sent
    simpa only [skipped, unwanted, slotExit, if_true, Bool.false_eq_true, if_false] using result

def heuristicGate (flags : Address) (lost : BitVec 8) (sent written : Address) : Bool :=
  flags &&& 0x1080 != 0 || lost != 0 || decide (sent < written) || finGate flags

private theorem slot_loadword {mapping : LinuxMapping} {footprint : Nat → Prop} {base pointer : Address}
    {entry s : RAMMachine} {off : Nat} (platform : PrefixPlatform allow mapping footprint base entry)
    (frame : BodyFrame footprint entry s) (pc : s.regs.get? .PC = some (address base off))
    (site : off ∈ sites) (src dst : regidx) (dest : Register) (imm : BitVec 12)
    (changed : dest = .x7 ∨ dest = .x16 ∨ dest = .x17 ∨ dest = .x31)
    (instruction : expand (instructionAt off) = .LOAD (imm, src, dst, false, 8))
    (before : (rX_bits src).run s = .ok pointer s)
    (source : (rX_bits src).run (staged base s off) = .ok pointer (staged base s off))
    (grant : ReadGrant allow mapping (staged base s off) (pointer + sign_extend (m := 64) imm) 8)
    (value : RegisterType dest)
    (written : (wX_bits dst (mappedBytes mapping (pointer + sign_extend (m := 64) imm) 8)).run
      (staged base s off) = .ok () (put (staged base s off) dest value)) :
    SlotPath allow footprint base entry s 1 (off + instructionWidth off) (linearWrite base s off dest value) := by
  refine slot_write platform frame pc site dest value changed ?_ (readAtLoad instruction before grant)
    (by simp only [FlowReady, instruction])
  unfold executeSite
  rw [instruction]
  exact load_word_effect source grant written

private theorem slot_loadbyte {mapping : LinuxMapping} {footprint : Nat → Prop} {base pointer : Address}
    {entry s : RAMMachine} {off : Nat} (platform : PrefixPlatform allow mapping footprint base entry)
    (frame : BodyFrame footprint entry s) (pc : s.regs.get? .PC = some (address base off))
    (site : off ∈ sites) (src dst : regidx) (dest : Register) (imm : BitVec 12)
    (changed : dest = .x7 ∨ dest = .x16 ∨ dest = .x17 ∨ dest = .x31)
    (instruction : expand (instructionAt off) = .LOAD (imm, src, dst, true, 1))
    (before : (rX_bits src).run s = .ok pointer s)
    (source : (rX_bits src).run (staged base s off) = .ok pointer (staged base s off))
    (grant : ReadGrant allow mapping (staged base s off) (pointer + sign_extend (m := 64) imm) 1)
    (value : RegisterType dest)
    (written : (wX_bits dst ((mappedBytes mapping (pointer + sign_extend (m := 64) imm) 1).zeroExtend 64)).run
      (staged base s off) = .ok () (put (staged base s off) dest value)) :
    SlotPath allow footprint base entry s 1 (off + instructionWidth off) (linearWrite base s off dest value) := by
  refine slot_write platform frame pc site dest value changed ?_ (readAtLoad instruction before grant)
    (by simp only [FlowReady, instruction])
  unfold executeSite
  rw [instruction]
  exact load_byte_effect source grant written

/-- Piggyback eligibility checks the combined control mask, lost ranges,
unsent bytes, and finally the shared FIN state. -/
theorem slot_heuristic {mapping : LinuxMapping} {footprint : Nat → Prop}
    {base conn slot flags : Address} {entry s : RAMMachine}
    (platform : PrefixPlatform allow mapping footprint base entry)
    (frame : BodyFrame footprint entry s) (pc : s.regs.get? .PC = some (address base 208))
    (atSlot : s.regs.get? .x6 = some slot) (atFlags : s.regs.get? .x7 = some flags)
    (reads : SlotReads allow mapping footprint entry conn slot) :
    let ready := heuristicGate flags (mappedBytes mapping (slot + 128) 1)
      (mappedBytes mapping (slot + 104) 8) (mappedBytes mapping (slot + 96) 8)
    ∃ n t, n ≤ 12 ∧ SlotPath allow footprint base entry s n (slotExit ready) t := by
  intro ready
  let masked := flags &&& 0x1080
  let lost := mappedBytes mapping (slot + 128) 1
  let sent := mappedBytes mapping (slot + 104) 8
  let written := mappedBytes mapping (slot + 96) 8
  have upper := slot_write platform frame pc (by decide) .x16 0x1000 (Or.inr (Or.inl rfl)) rfl
  let q0 := linearWrite base s 208 .x16 0x1000
  have addEffect : (executeSite (instructionAt 210)).run (staged base q0 210) =
      .ok (.Retire_Success ()) (put (staged base q0 210) .x16 0x1080) := by
    change (execute_ITYPE 128 (r 16) (r 16) .ADDI).run (staged base q0 210) = _
    exact addi_effect _ _ _ _ (stage_read16 (linearWrite_value _ _ _ _ _ (by decide))) rfl
  have add := slot_write platform upper.frame (off := 210) upper.pc (by decide)
    .x16 0x1080 (Or.inr (Or.inl rfl)) addEffect
  let q1 := linearWrite base q0 210 .x16 0x1080
  have flags1 : q1.regs.get? .x7 = some flags :=
    (linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      ((linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans atFlags)
  have maskEffect : (executeSite (instructionAt 214)).run (staged base q1 214) =
      .ok (.Retire_Success ()) (put (staged base q1 214) .x16 masked) := by
    change (execute_RTYPE (r 16) (r 7) (r 16) .AND).run (staged base q1 214) = _
    exact and_effect _ _ _ _ _ (stage_read7 flags1)
      (stage_read16 (linearWrite_value _ _ _ _ _ (by decide))) rfl
  have mask := slot_write platform add.frame (off := 214) add.pc (by decide) .x16 masked
    (Or.inr (Or.inl rfl)) maskEffect
  let q2 := linearWrite base q1 214 .x16 masked
  let hasControls := masked != 0
  have ctrl := slot_branchZero platform mask.frame (off := 218) (target := 252) mask.pc
    (by decide) (by decide) 34 (r 16) masked .BNE hasControls rfl (Or.inr rfl) (by decide)
    (stage_read16 (linearWrite_value _ _ _ _ _ (by decide))) rfl
  let q3 := routed base q2 218 252 hasControls
  have first := ((upper.append add).append mask).append ctrl
  cases control : hasControls
  · have atLost : q3.regs.get? .PC = some (address base 222) := by
      simpa only [q3, control, Bool.false_eq_true, if_false] using ctrl.pc
    have lostRead := slot_loadbyte platform ctrl.frame atLost (by decide) (r 6) (r 16) .x16 128
      (Or.inr (Or.inl rfl)) rfl (source6 (first.regs.slot.trans atSlot)) (stage_read6 (first.regs.slot.trans atSlot))
      (reads.lost _ (stageBodyFrame ctrl.frame)) (lost.zeroExtend 64) rfl
    let q4 := linearWrite base q3 222 .x16 (lost.zeroExtend 64)
    let hasLoss := lost.zeroExtend 64 != (0 : Address)
    have loss := slot_branchZero platform lostRead.frame (off := 226) (target := 252) lostRead.pc
      (by decide) (by decide) 26 (r 16) (lost.zeroExtend 64) .BNE hasLoss rfl (Or.inr rfl)
      (by decide) (stage_read16 (linearWrite_value _ _ _ _ _ (by decide))) rfl
    let q5 := routed base q4 226 252 hasLoss
    have throughLoss : SlotPath allow footprint base entry s 6
        (if hasLoss then 252 else 230) q5 := by
      have f : SlotPath allow footprint base entry s 4 222 q3 := by
        simpa only [q3, control, Bool.false_eq_true, if_false] using first
      exact (f.append lostRead).append loss
    have lossEq : hasLoss = (lost != 0) := by
      by_cases h : lost = 0
      · simp [hasLoss, h]
      · have wide : lost.zeroExtend 64 ≠ (0 : Address) := by
          intro eq
          apply h
          have := congrArg (·.truncate 8) eq
          simpa [BitVec.zeroExtend, BitVec.truncate, BitVec.setWidth_setWidth] using this
        exact (bne_iff_ne.mpr wide).trans (bne_iff_ne.mpr h).symm
    cases lostFlag : hasLoss
    · have atSent : q5.regs.get? .PC = some (address base 230) := by
        simpa only [lostFlag, Bool.false_eq_true, if_false] using throughLoss.pc
      have sentRead := slot_loadword platform throughLoss.frame atSent (by decide) (r 6) (r 16) .x16 104
        (Or.inr (Or.inl rfl)) rfl (source6 (throughLoss.regs.slot.trans atSlot)) (stage_read6 (throughLoss.regs.slot.trans atSlot))
        (reads.sent _ (stageBodyFrame throughLoss.frame)) sent rfl
      let q6 := linearWrite base q5 230 .x16 sent
      have doneRead := slot_loadword platform sentRead.frame (off := 234) sentRead.pc (by decide)
        (r 6) (r 17) .x17 96 (Or.inr (Or.inr (Or.inl rfl))) rfl
        (source6 (sentRead.regs.slot.trans (throughLoss.regs.slot.trans atSlot))) (stage_read6 (sentRead.regs.slot.trans (throughLoss.regs.slot.trans atSlot)))
        (reads.written _ (stageBodyFrame sentRead.frame)) written rfl
      let q7 := linearWrite base q6 234 .x17 written
      have atSentWord : q7.regs.get? .x16 = some sent :=
        (linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
          (linearWrite_value _ _ _ _ _ (by decide))
      let added := decide (sent < written)
      have newBytes := slot_branch platform doneRead.frame (off := 238) (target := 252) doneRead.pc
        (by decide) (by decide) 14 (r 16) (r 17) sent written .BLTU added rfl
        (Or.inr (Or.inl rfl)) (by decide) (stage_read16 atSentWord)
        (stage_read17 (linearWrite_value _ _ _ _ _ (by decide))) rfl
      let q8 := routed base q7 238 252 added
      have toBytes : SlotPath allow footprint base entry s 9 (if added then 252 else 242) q8 := by
        have l : SlotPath allow footprint base entry s 6 230 q5 := by
          simpa only [lostFlag, Bool.false_eq_true, if_false] using throughLoss
        exact ((l.append sentRead).append doneRead).append newBytes
      cases bytesFlag : added
      · have toFin : SlotPath allow footprint base entry s 9 242 q8 := by
          simpa only [bytesFlag, Bool.false_eq_true, if_false] using toBytes
        have atFinFlags : q8.regs.get? .x7 = some flags :=
          (routed_reg _ _ _ _ _ _ (by decide) (by decide)).trans
            ((linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
              ((linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
                ((routed_reg _ _ _ _ _ _ (by decide) (by decide)).trans
                  ((linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
                    ((routed_reg _ _ _ _ _ _ (by decide) (by decide)).trans
                      ((linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans flags1))))))
        obtain ⟨t, fin⟩ := slot_fin platform toFin.frame toFin.pc atFinFlags
        have readyEq : ready = finGate flags := by
          change ((hasControls || (lost != 0) || added || finGate flags)) = _
          simp only [control, ← lossEq, lostFlag, bytesFlag, Bool.false_or]
        exact ⟨12, t, by decide, readyEq.symm ▸ (toFin.append fin)⟩
      · have readyEq : ready = true := by
          change ((hasControls || (lost != 0) || added || finGate flags)) = _
          simp only [bytesFlag, Bool.or_true, Bool.true_or]
        exact ⟨9, q8, by decide,
          by simpa only [readyEq, slotExit, bytesFlag, if_true] using toBytes⟩
    · have readyEq : ready = true := by
        change ((hasControls || (lost != 0) || decide (sent < written) || finGate flags)) = _
        simp only [← lossEq, lostFlag, Bool.or_true, Bool.true_or]
      exact ⟨6, q5, by decide, by simpa only [lostFlag, readyEq, slotExit, if_true] using throughLoss⟩
  · have readyEq : ready = true := by
      change ((hasControls || (lost != 0) || decide (sent < written) || finGate flags)) = _
      simp only [control, Bool.true_or]
    exact ⟨4, q3, by decide, by simpa only [q3, control, readyEq, slotExit, if_true] using first⟩

private theorem slot_jump {mapping : LinuxMapping} {footprint : Nat → Prop}
    {base : Address} {entry s : RAMMachine} {off target : Nat}
    (platform : PrefixPlatform allow mapping footprint base entry)
    (frame : BodyFrame footprint entry s) (pc : s.regs.get? .PC = some (address base off))
    (site : off ∈ sites) (targetSite : target ∈ sites)
    (imm : BitVec 21) (instruction : expand (instructionAt off) = .JAL (imm, r 0))
    (delta : BitVec.ofNat 64 off + sign_extend (m := 64) imm = BitVec.ofNat 64 target) :
    SlotPath allow footprint base entry s 1 target (routed base s off target true) := by
  let q := staged base s off
  let next := address base off + (if isRVC (half off) then 2 else 4)
  have atPC : q.regs.get? .PC = some (address base off) := by
    unfold q staged
    rwa [read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)]
  have atNext : q.regs.get? .nextPC = some next := read_put _ _ _
  have addr : address base off + sign_extend (m := 64) imm = address base target := by
    simp only [address, BitVec.add_assoc, delta]
  have atStage := platform.fetch q (stageBodyFrame frame) off site
  have align : Sail.BitVec.access (address base off + sign_extend (m := 64) imm) 0 = 0#1 :=
    addr.symm ▸ (platform.fetch s frame target targetSite).aligned
  have edge := permit_jump q _ align atStage.compressed
  have zeroWrite (m : RAMMachine) : (wX_bits (r 0) next).run m = .ok () m := rfl
  have effect : (executeSite (instructionAt off)).run q =
      .ok (.Retire_Success ()) (put q .nextPC (address base target)) := by
    unfold executeSite
    rw [instruction, ← addr]
    simp only [execute_JAL, run_bind, run_pure, run_read _ .PC _ atPC,
      show (get_next_pc ()).run q = .ok next q from run_read _ .nextPC _ atNext, edge, zeroWrite]
  have permission := platform.fetch s frame off site
  obtain ⟨enabled, zmmul⟩ := permission.zmmul
  have ran : ExactSteps allow base 1 s (routed base s off target true) := .next site pc
    (retire_site site pc permission.aligned permission.fetched permission.compressed
      permission.landing permission.multiply zmmul effect (read_put _ _ _)) rfl (by
    simp only [routed, if_true, q, staged, outputAfterPut (by decide : Register.PC ≠ .x13),
      outputAfterPut (by decide : Register.nextPC ≠ .x13)]) (by
        apply readAtNone
        simp only [Quic.Expected.AppPending.RISCV64.observed, instruction])
    ⟨⟨_, _, effect, read_put _ _ _, rfl⟩, by
      simpa only [FlowReady, instruction] using And.intro atStage.compressed align, by
        simp only [routed, if_true, q, staged, linkAfterPut (by decide : Register.PC ≠ .x1),
          linkAfterPut (by decide : Register.nextPC ≠ .x1)]⟩ (.done _)
  exact ⟨ran, bodyFrame_trans frame (routed_frame _ _ _ _ _ _), routed_pc _ _ _ _ _, routed_mem _ _ _ _ _,
    scanRegs_route _ _ _ _ _, routed_reg _ _ _ _ _ _ (by decide) (by decide),
    routed_reg _ _ _ _ _ _ (by decide) (by decide)⟩

/-- Credit for new bytes must be available at both the stream and connection. -/
theorem slot_credit {mapping : LinuxMapping} {footprint : Nat → Prop}
    {base conn slot sent : Address} {entry s : RAMMachine}
    (platform : PrefixPlatform allow mapping footprint base entry)
    (frame : BodyFrame footprint entry s) (pc : s.regs.get? .PC = some (address base 168))
    (atSlot : s.regs.get? .x6 = some slot) (atSent : s.regs.get? .x16 = some sent)
    (atConn : s.regs.get? .x11 = some conn)
    (reads : SlotReads allow mapping footprint entry conn slot) :
    let credit := decide (sent < mappedBytes mapping (slot + 120) 8) &&
      decide (mappedBytes mapping (conn + 2120) 8 < mappedBytes mapping (conn + 2112) 8)
    ∃ n t, n ≤ 8 ∧ SlotPath allow footprint base entry s n (slotExit credit) t := by
  intro credit
  let limit := mappedBytes mapping (slot + 120) 8
  let connSent := mappedBytes mapping (conn + 2120) 8
  let connLimit := mappedBytes mapping (conn + 2112) 8
  have limitRead := slot_loadword platform frame pc (by decide) (r 6) (r 17) .x17 120
    (Or.inr (Or.inr (Or.inl rfl))) rfl (source6 atSlot) (stage_read6 atSlot)
    (reads.limit _ (stageBodyFrame frame)) limit rfl
  let q0 := linearWrite base s 168 .x17 limit
  have qSent : q0.regs.get? .x16 = some sent :=
    (linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans atSent
  let noStream := decide (limit.toNat ≤ sent.toNat)
  have streamGate := slot_branch platform limitRead.frame (off := 172) (target := 78)
    limitRead.pc (by decide) (by decide) (-94) (r 16) (r 17) sent limit .BGEU noStream rfl
    (Or.inl rfl) (by decide) (stage_read16 qSent)
    (stage_read17 (linearWrite_value _ _ _ _ _ (by decide))) rfl
  let q1 := routed base q0 172 78 noStream
  have throughStream := limitRead.append streamGate
  let haveStream := decide (sent < limit)
  have streamEq : haveStream = !noStream := by
    change decide (sent.toNat < limit.toNat) = !decide (limit.toNat ≤ sent.toNat)
    by_cases h : limit.toNat ≤ sent.toNat <;> simp [h] <;> omega
  cases streamFail : noStream
  · have startConn : SlotPath allow footprint base entry s 2 176 q1 := by
      simpa only [q1, streamFail, Bool.false_eq_true, if_false] using throughStream
    let large := conn + (2047 : Address)
    have largeEffect : (executeSite (instructionAt 176)).run (staged base q1 176) =
        .ok (.Retire_Success ()) (put (staged base q1 176) .x31 large) := by
      have ptr := (startConn.regs.scan .x11 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans atConn
      change (execute_ITYPE 2047 (r 11) (r 31) .ADDI).run (staged base q1 176) = _
      exact addi_effect _ _ _ _ (stage_read11 ptr) rfl
    have largePath := slot_write platform startConn.frame startConn.pc (by decide) .x31 large
      (Or.inr (Or.inr (Or.inr rfl))) largeEffect
    let q2 := linearWrite base q1 176 .x31 large
    have sentEffect : (executeSite (instructionAt 180)).run (staged base q2 180) =
        .ok (.Retire_Success ()) (put (staged base q2 180) .x16 connSent) := by
      have addr : large + sign_extend (m := 64) (73#12) = conn + 2120 := by
        change (conn + 2047) + 73 = conn + 2120
        rw [BitVec.add_assoc]
        rfl
      change (execute_LOAD 73 (r 31) (r 16) false 8).run (staged base q2 180) = _
      refine load_word_effect (imm := 73#12) (stage_read31 (linearWrite_value _ _ _ _ _ (by decide)))
        (addr.symm ▸ reads.connSent (staged base q2 180) (stageBodyFrame largePath.frame)) ?_
      rw [addr]
      rfl
    have sentPath := slot_write platform largePath.frame (off := 180) largePath.pc (by decide) .x16 connSent
      (Or.inr (Or.inl rfl)) sentEffect (by
        apply readAtLoad (mapping := mapping) (allow := allow) (base := base) (off := 180) (imm := 73)
          (dst := r 16) (unsigned := false) (width := 8) rfl (source31 (linearWrite_value _ _ _ _ _ (by decide)))
        change ReadGrant allow mapping (staged base q2 180) ((conn + 2047) + 73) 8
        rw [BitVec.add_assoc]
        exact (reads.connSent (staged base q2 180) (stageBodyFrame largePath.frame)))
    let q3 := linearWrite base q2 180 .x16 connSent
    have throughSent := (startConn.append largePath).append sentPath
    have againEffect : (executeSite (instructionAt 184)).run (staged base q3 184) =
        .ok (.Retire_Success ()) (put (staged base q3 184) .x31 large) := by
      have ptr := (throughSent.regs.scan .x11 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans atConn
      change (execute_ITYPE 2047 (r 11) (r 31) .ADDI).run (staged base q3 184) = _
      exact addi_effect _ _ _ _ (stage_read11 ptr) rfl
    have againPath := slot_write platform sentPath.frame (off := 184) sentPath.pc (by decide) .x31 large
      (Or.inr (Or.inr (Or.inr rfl))) againEffect
    let q4 := linearWrite base q3 184 .x31 large
    have limitEffect : (executeSite (instructionAt 188)).run (staged base q4 188) =
        .ok (.Retire_Success ()) (put (staged base q4 188) .x17 connLimit) := by
      have addr : large + sign_extend (m := 64) (65#12) = conn + 2112 := by
        change (conn + 2047) + 65 = conn + 2112
        rw [BitVec.add_assoc]
        rfl
      change (execute_LOAD 65 (r 31) (r 17) false 8).run (staged base q4 188) = _
      refine load_word_effect (imm := 65#12) (stage_read31 (linearWrite_value _ _ _ _ _ (by decide)))
        (addr.symm ▸ reads.connLimit (staged base q4 188) (stageBodyFrame againPath.frame)) ?_
      rw [addr]
      rfl
    have connLimitPath := slot_write platform againPath.frame (off := 188) againPath.pc (by decide)
      .x17 connLimit (Or.inr (Or.inr (Or.inl rfl))) limitEffect (by
        apply readAtLoad (mapping := mapping) (allow := allow) (base := base) (off := 188) (imm := 65)
          (dst := r 17) (unsigned := false) (width := 8) rfl (source31 (linearWrite_value _ _ _ _ _ (by decide)))
        change ReadGrant allow mapping (staged base q4 188) ((conn + 2047) + 65) 8
        rw [BitVec.add_assoc]
        exact (reads.connLimit (staged base q4 188) (stageBodyFrame againPath.frame)))
    let q5 := linearWrite base q4 188 .x17 connLimit
    have sentReg : q5.regs.get? .x16 = some connSent :=
      (linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
          (linearWrite_value _ _ _ _ _ (by decide)))
    let haveConn := decide (connSent < connLimit)
    have connGate := slot_branch platform connLimitPath.frame (off := 192) (target := 252)
      connLimitPath.pc (by decide) (by decide) 60 (r 16) (r 17) connSent connLimit .BLTU haveConn rfl
      (Or.inr (Or.inl rfl)) (by decide) (stage_read16 sentReg)
      (stage_read17 (linearWrite_value _ _ _ _ _ (by decide))) rfl
    let q6 := routed base q5 192 252 haveConn
    have whole := ((throughSent.append againPath).append connLimitPath).append connGate
    have creditEq : credit = haveConn := by
      change (haveStream && haveConn) = haveConn
      simp only [streamEq, streamFail, Bool.not_false, Bool.true_and]
    cases c : haveConn
    · have endHere : SlotPath allow footprint base entry s 7 196 q6 := by
        simpa only [q6, c, Bool.false_eq_true, if_false] using whole
      have again := slot_jump platform endHere.frame endHere.pc (by decide)
        (target := 78) (by decide) (-118) rfl (by decide)
      refine ⟨8, routed base q6 196 78 true, by decide, ?_⟩
      simpa only [creditEq, c, slotExit, Bool.false_eq_true, if_false] using endHere.append again
    · exact ⟨7, q6, by decide, by simpa only [q6, creditEq, c, slotExit, if_true] using whole⟩
  · have creditEq : credit = false := by
      change (haveStream && _) = false
      simp only [streamEq, streamFail, Bool.not_true, Bool.false_and]
    exact ⟨2, q1, by decide, by simpa only [q1, streamFail, creditEq, slotExit, if_true,
      Bool.false_eq_true, if_false] using throughStream⟩

private theorem slot_strict_fin {mapping : LinuxMapping} {footprint : Nat → Prop}
    {base flags : Address} {entry s : RAMMachine}
    (platform : PrefixPlatform allow mapping footprint base entry)
    (frame : BodyFrame footprint entry s) (pc : s.regs.get? .PC = some (address base 198))
    (atFlags : s.regs.get? .x7 = some flags) :
    ∃ n t, n ≤ 6 ∧ SlotPath allow footprint base entry s n
      (slotExit (flags &&& 0x80 != 0 || finGate flags)) t := by
  let masked := flags &&& 0x80
  have maskEffect : (executeSite (instructionAt 198)).run (staged base s 198) =
      .ok (.Retire_Success ()) (put (staged base s 198) .x16 masked) := by
    change (execute_ITYPE 128 (r 7) (r 16) .ANDI).run (staged base s 198) = _
    exact andi_effect _ _ _ _ (stage_read7 atFlags) rfl
  have mask := slot_write platform frame pc (by decide) .x16 masked (Or.inr (Or.inl rfl)) maskEffect
  let q := linearWrite base s 198 .x16 masked
  let take := masked != 0
  have gate := slot_branchZero platform mask.frame (off := 202) (target := 252) mask.pc
    (by decide) (by decide) 50 (r 16) masked .BNE take rfl (Or.inr rfl) (by decide)
    (stage_read16 (linearWrite_value _ _ _ _ _ (by decide))) rfl
  have two := mask.append gate
  let u := routed base q 202 252 take
  change ∃ n t, n ≤ 6 ∧ SlotPath allow footprint base entry s n (slotExit (take || finGate flags)) t
  cases lostFin : take
  · have toJump : SlotPath allow footprint base entry s 2 206 u := by
      simpa only [u, lostFin, Bool.false_eq_true, if_false] using two
    have jumped := slot_jump platform toJump.frame toJump.pc (by decide) (target := 242)
      (by decide) 36 rfl (by decide)
    have flagsAfter : (routed base u 206 242 true).regs.get? .x7 = some flags :=
      (routed_reg _ _ _ _ _ _ (by decide) (by decide)).trans
        ((routed_reg _ _ _ _ _ _ (by decide) (by decide)).trans
          ((linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans atFlags))
    obtain ⟨t, fin⟩ := slot_fin platform jumped.frame jumped.pc flagsAfter
    exact ⟨6, t, by decide, by simpa only [lostFin, Bool.false_or] using (toJump.append jumped).append fin⟩
  · exact ⟨2, u, by decide, by simpa only [u, lostFin, Bool.true_or, slotExit, if_true] using two⟩

def strictDataGate (flags : Address) (lost : BitVec 8) (sent written streamLimit connSent connLimit : Address) : Bool :=
  lost != 0 || (if sent = written then flags &&& 0x80 != 0 || finGate flags
    else decide (sent < written) && decide (sent < streamLimit) && decide (connSent < connLimit))

/-- Read the lost-range count and classify equal, exhausted, or credit-limited
offsets. Retransmissions and a FIN at the written offset bypass credit. -/
theorem slot_strict_data {mapping : LinuxMapping} {footprint : Nat → Prop}
    {base conn slot flags : Address} {entry s : RAMMachine}
    (platform : PrefixPlatform allow mapping footprint base entry)
    (frame : BodyFrame footprint entry s) (pc : s.regs.get? .PC = some (address base 144))
    (atSlot : s.regs.get? .x6 = some slot) (atConn : s.regs.get? .x11 = some conn)
    (atFlags : s.regs.get? .x7 = some flags)
    (reads : SlotReads allow mapping footprint entry conn slot) :
    let pending := strictDataGate flags (mappedBytes mapping (slot + 128) 1)
      (mappedBytes mapping (slot + 104) 8) (mappedBytes mapping (slot + 96) 8)
      (mappedBytes mapping (slot + 120) 8) (mappedBytes mapping (conn + 2120) 8)
      (mappedBytes mapping (conn + 2112) 8)
    ∃ n t, n ≤ 14 ∧ SlotPath allow footprint base entry s n (slotExit pending) t := by
  intro pending
  let lost := mappedBytes mapping (slot + 128) 1
  let sent := mappedBytes mapping (slot + 104) 8
  let written := mappedBytes mapping (slot + 96) 8
  have lostRead := slot_loadbyte platform frame pc (by decide) (r 6) (r 16) .x16 128
    (Or.inr (Or.inl rfl)) rfl (source6 atSlot) (stage_read6 atSlot)
    (reads.lost _ (stageBodyFrame frame)) (lost.zeroExtend 64) rfl
  let q0 := linearWrite base s 144 .x16 (lost.zeroExtend 64)
  let hasLoss := lost.zeroExtend 64 != (0 : Address)
  have loss := slot_branchZero platform lostRead.frame (off := 148) (target := 252) lostRead.pc
    (by decide) (by decide) 104 (r 16) (lost.zeroExtend 64) .BNE hasLoss rfl (Or.inr rfl)
    (by decide) (stage_read16 (linearWrite_value _ _ _ _ _ (by decide))) rfl
  let q1 := routed base q0 148 252 hasLoss
  have throughLoss := lostRead.append loss
  have lossEq : hasLoss = (lost != 0) := by
    by_cases h : lost = 0
    · simp [hasLoss, h]
    · have wide : lost.zeroExtend 64 ≠ (0 : Address) := by
        intro eq
        apply h
        have := congrArg (·.truncate 8) eq
        simpa [BitVec.zeroExtend, BitVec.truncate, BitVec.setWidth_setWidth] using this
      exact (bne_iff_ne.mpr wide).trans (bne_iff_ne.mpr h).symm
  cases lostFlag : hasLoss
  · have toSent : SlotPath allow footprint base entry s 2 152 q1 := by
      simpa only [q1, lostFlag, Bool.false_eq_true, if_false] using throughLoss
    have sentRead := slot_loadword platform toSent.frame toSent.pc (by decide) (r 6) (r 16) .x16 104
      (Or.inr (Or.inl rfl)) rfl (source6 (toSent.regs.slot.trans atSlot)) (stage_read6 (toSent.regs.slot.trans atSlot))
      (reads.sent _ (stageBodyFrame toSent.frame)) sent rfl
    let q2 := linearWrite base q1 152 .x16 sent
    have writtenRead := slot_loadword platform sentRead.frame (off := 156) sentRead.pc (by decide)
      (r 6) (r 17) .x17 96 (Or.inr (Or.inr (Or.inl rfl))) rfl
      (source6 (sentRead.regs.slot.trans (toSent.regs.slot.trans atSlot))) (stage_read6 (sentRead.regs.slot.trans (toSent.regs.slot.trans atSlot)))
      (reads.written _ (stageBodyFrame sentRead.frame)) written rfl
    let q3 := linearWrite base q2 156 .x17 written
    have atSentWord : q3.regs.get? .x16 = some sent :=
      (linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        (linearWrite_value _ _ _ _ _ (by decide))
    have atWritten : q3.regs.get? .x17 = some written := linearWrite_value _ _ _ _ _ (by decide)
    let equal := sent == written
    have equalGate := slot_branch platform writtenRead.frame (off := 160) (target := 198) writtenRead.pc
      (by decide) (by decide) 38 (r 16) (r 17) sent written .BEQ equal rfl
      (Or.inr (Or.inr (Or.inl rfl))) (by decide) (stage_read16 atSentWord) (stage_read17 atWritten) rfl
    let q4 := routed base q3 160 198 equal
    have throughEq := ((toSent.append sentRead).append writtenRead).append equalGate
    by_cases finOnly : sent = written
    · have equalYes : equal = true := beq_iff_eq.mpr finOnly
      have atFin : SlotPath allow footprint base entry s 5 198 q4 := by
        simpa only [q4, equalYes, if_true] using throughEq
      have flagsAfter : q4.regs.get? .x7 = some flags :=
        (routed_reg _ _ _ _ _ _ (by decide) (by decide)).trans
          ((linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
            ((linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
              ((routed_reg _ _ _ _ _ _ (by decide) (by decide)).trans
                ((linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans atFlags))))
      obtain ⟨n, t, bound, finPath⟩ := slot_strict_fin platform atFin.frame atFin.pc flagsAfter
      have pendingEq : pending = (flags &&& 0x80 != 0 || finGate flags) := by
        simp only [pending, strictDataGate, lost, sent, written, ← lossEq, lostFlag,
          if_pos finOnly, Bool.false_or]
      exact ⟨5 + n, t, by omega, pendingEq.symm ▸ (atFin.append finPath)⟩
    · have equalNo : equal = false := beq_eq_false_iff_ne.mpr finOnly
      have atMore : SlotPath allow footprint base entry s 5 164 q4 := by
        simpa only [q4, equalNo, Bool.false_eq_true, if_false] using throughEq
      let beyond := decide (written < sent)
      have more := slot_branch platform atMore.frame (off := 164) (target := 78) atMore.pc
        (by decide) (by decide) (-86) (r 17) (r 16) written sent .BLTU beyond rfl
        (Or.inr (Or.inl rfl)) (by decide)
        (stage_read17 ((routed_reg _ _ _ _ _ _ (by decide) (by decide)).trans atWritten))
        (stage_read16 ((routed_reg _ _ _ _ _ _ (by decide) (by decide)).trans atSentWord)) rfl
      let q5 := routed base q4 164 78 beyond
      have throughMore := atMore.append more
      have remaining : decide (sent < written) = !beyond := by
        change decide (sent.toNat < written.toNat) = !decide (written.toNat < sent.toNat)
        have neNat : sent.toNat ≠ written.toNat := fun h => finOnly (BitVec.eq_of_toNat_eq h)
        by_cases h : written.toNat < sent.toNat <;> simp [h] <;> omega
      have pendingEq : pending = (!beyond &&
          decide (sent < mappedBytes mapping (slot + 120) 8) &&
          decide (mappedBytes mapping (conn + 2120) 8 < mappedBytes mapping (conn + 2112) 8)) := by
        simp only [pending, strictDataGate, lost, sent, written, ← lossEq, lostFlag, if_neg finOnly,
          Bool.false_or, remaining]
      cases beyondFlag : beyond
      · have setupCredit : SlotPath allow footprint base entry s 6 168 q5 := by
          simpa only [q5, beyondFlag, Bool.false_eq_true, if_false] using throughMore
        have keepConn := (setupCredit.regs.scan .x11 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans atConn
        have keepSent : q5.regs.get? .x16 = some sent :=
          (routed_reg _ _ _ _ _ _ (by decide) (by decide)).trans
            ((routed_reg _ _ _ _ _ _ (by decide) (by decide)).trans atSentWord)
        obtain ⟨n, t, bound, creditPath⟩ := slot_credit platform setupCredit.frame setupCredit.pc
          (setupCredit.regs.slot.trans atSlot) keepSent keepConn reads
        refine ⟨6 + n, t, by omega, ?_⟩
        simpa only [pendingEq, beyondFlag, Bool.not_false, Bool.true_and] using setupCredit.append creditPath
      · exact ⟨6, q5, by decide, by simpa only [q5, pendingEq, beyondFlag, Bool.not_true, Bool.false_and,
          slotExit, if_true, Bool.false_eq_true, if_false] using throughMore⟩
  · have pendingEq : pending = true := by
      simp only [pending, strictDataGate, lost, ← lossEq, lostFlag, Bool.true_or]
    exact ⟨2, q1, by decide, by simpa only [q1, pendingEq, lostFlag, slotExit, if_true] using throughLoss⟩

def receiveGate (flags : Address) : Bool := flags &&& 0x1000 != 0 && flags &&& 0x100 == 0

private theorem slot_receive_gate {mapping : LinuxMapping} {footprint : Nat → Prop}
    {base flags : Address} {entry s : RAMMachine}
    (platform : PrefixPlatform allow mapping footprint base entry)
    (frame : BodyFrame footprint entry s) (pc : s.regs.get? .PC = some (address base 114))
    (atFlags : s.regs.get? .x7 = some flags) :
    ∃ n t, n ≤ 5 ∧ SlotPath allow footprint base entry s n (if receiveGate flags then 252 else 132) t ∧
      t.regs.get? .x7 = some flags := by
  let maxData := flags &&& 0x1000
  let recvDone := flags &&& 0x100
  have upper := slot_write platform frame pc (by decide) .x16 0x1000 (Or.inr (Or.inl rfl)) rfl
  let q0 := linearWrite base s 114 .x16 0x1000
  have atQFlags : q0.regs.get? .x7 = some flags :=
    (linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans atFlags
  have maxEffect : (executeSite (instructionAt 116)).run (staged base q0 116) =
      .ok (.Retire_Success ()) (put (staged base q0 116) .x16 maxData) := by
    change (execute_RTYPE (r 16) (r 7) (r 16) .AND).run (staged base q0 116) = _
    exact and_effect _ _ _ _ _ (stage_read7 atQFlags)
      (stage_read16 (linearWrite_value _ _ _ _ _ (by decide))) rfl
  have masked := slot_write platform upper.frame (off := 116) upper.pc (by decide) .x16 maxData
    (Or.inr (Or.inl rfl)) maxEffect
  let q1 := linearWrite base q0 116 .x16 maxData
  let skip := maxData == 0
  have gate := slot_branchZero platform masked.frame (off := 120) (target := 132) masked.pc
    (by decide) (by decide) 12 (r 16) maxData .BEQ skip rfl (Or.inl rfl) (by decide)
    (stage_read16 (linearWrite_value _ _ _ _ _ (by decide))) rfl
  let q2 := routed base q1 120 132 skip
  have throughMax := (upper.append masked).append gate
  have q2Flags : q2.regs.get? .x7 = some flags :=
    (routed_reg _ _ _ _ _ _ (by decide) (by decide)).trans
      ((linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans atQFlags)
  by_cases noMax : maxData = 0
  · have skipped : skip = true := beq_iff_eq.mpr noMax
    have result : receiveGate flags = false := by
      change ((maxData != 0) && (recvDone == 0)) = false
      simp [noMax]
    exact ⟨3, q2, by decide, by simpa only [q2, skipped, result, if_true, Bool.false_eq_true, if_false]
      using throughMax, q2Flags⟩
  · have notSkipped : skip = false := beq_eq_false_iff_ne.mpr noMax
    have atDone : SlotPath allow footprint base entry s 3 124 q2 := by
      simpa only [q2, notSkipped, Bool.false_eq_true, if_false] using throughMax
    have doneEffect : (executeSite (instructionAt 124)).run (staged base q2 124) =
        .ok (.Retire_Success ()) (put (staged base q2 124) .x16 recvDone) := by
      change (execute_ITYPE 256 (r 7) (r 16) .ANDI).run (staged base q2 124) = _
      exact andi_effect _ _ _ _ (stage_read7 q2Flags) rfl
    have doneMask := slot_write platform atDone.frame atDone.pc (by decide) .x16 recvDone
      (Or.inr (Or.inl rfl)) doneEffect
    let q3 := linearWrite base q2 124 .x16 recvDone
    let viable := recvDone == 0
    have doneGate := slot_branchZero platform doneMask.frame (off := 128) (target := 252) doneMask.pc
      (by decide) (by decide) 124 (r 16) recvDone .BEQ viable rfl (Or.inl rfl) (by decide)
      (stage_read16 (linearWrite_value _ _ _ _ _ (by decide))) rfl
    let q4 := routed base q3 128 252 viable
    have result : receiveGate flags = viable := by
      change ((maxData != 0) && viable) = viable
      rw [bne_iff_ne.mpr noMax, Bool.true_and]
    exact ⟨5, q4, by decide, by simpa only [result] using (atDone.append doneMask).append doneGate,
      (routed_reg _ _ _ _ _ _ (by decide) (by decide)).trans
        ((linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans q2Flags)⟩

def sendReset (flags : Address) : Bool := ((flags >>> 11) &&& 1) != 0

private theorem slot_send_gate {mapping : LinuxMapping} {footprint : Nat → Prop}
    {base flags : Address} {entry s : RAMMachine}
    (platform : PrefixPlatform allow mapping footprint base entry)
    (frame : BodyFrame footprint entry s) (pc : s.regs.get? .PC = some (address base 132))
    (atFlags : s.regs.get? .x7 = some flags) :
    ∃ t, SlotPath allow footprint base entry s 3 (if sendReset flags then 78 else 144) t ∧
      t.regs.get? .x7 = some flags := by
  let shifted := flags >>> 11
  let masked := shifted &&& 1
  have shiftEffect : (executeSite (instructionAt 132)).run (staged base s 132) =
      .ok (.Retire_Success ()) (put (staged base s 132) .x16 shifted) := by
    change (execute_SHIFTIOP 11 (r 7) (r 16) .SRLI).run (staged base s 132) = _
    simp only [execute_SHIFTIOP, run_bind, stage_read7 atFlags, run_pure]
    rfl
  have shift := slot_write platform frame pc (by decide) .x16 shifted
    (Or.inr (Or.inl rfl)) shiftEffect
  let q0 := linearWrite base s 132 .x16 shifted
  have maskEffect : (executeSite (instructionAt 136)).run (staged base q0 136) =
      .ok (.Retire_Success ()) (put (staged base q0 136) .x16 masked) := by
    change (execute_ITYPE 1 (r 16) (r 16) .ANDI).run (staged base q0 136) = _
    exact andi_effect _ _ _ _ (stage_read16 (linearWrite_value _ _ _ _ _ (by decide))) rfl
  have mask := slot_write platform shift.frame (off := 136) shift.pc (by decide) .x16 masked
    (Or.inr (Or.inl rfl)) maskEffect
  let q1 := linearWrite base q0 136 .x16 masked
  have gate := slot_branchZero platform mask.frame (off := 140) (target := 78) mask.pc
    (by decide) (by decide) (-62) (r 16) masked .BNE (sendReset flags) rfl (Or.inr rfl)
    (by decide) (stage_read16 (linearWrite_value _ _ _ _ _ (by decide))) rfl
  exact ⟨_, (shift.append mask).append gate, (routed_reg _ _ _ _ _ _ (by decide) (by decide)).trans
    ((linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      ((linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans atFlags))⟩

def strictGate (mapping : LinuxMapping) (conn slot flags : Address) : Bool :=
  receiveGate flags || (!sendReset flags &&
    strictDataGate flags (mappedBytes mapping (slot + 128) 1)
      (mappedBytes mapping (slot + 104) 8) (mappedBytes mapping (slot + 96) 8)
      (mappedBytes mapping (slot + 120) 8) (mappedBytes mapping (conn + 2120) 8)
      (mappedBytes mapping (conn + 2112) 8))

theorem slot_strict {mapping : LinuxMapping} {footprint : Nat → Prop}
    {base conn slot flags : Address} {entry s : RAMMachine}
    (platform : PrefixPlatform allow mapping footprint base entry)
    (frame : BodyFrame footprint entry s) (pc : s.regs.get? .PC = some (address base 114))
    (atSlot : s.regs.get? .x6 = some slot) (atConn : s.regs.get? .x11 = some conn)
    (atFlags : s.regs.get? .x7 = some flags)
    (reads : SlotReads allow mapping footprint entry conn slot) :
    ∃ n t, n ≤ 22 ∧ SlotPath allow footprint base entry s n (slotExit (strictGate mapping conn slot flags)) t := by
  obtain ⟨receiveCount, q, receiveBound, receivePath, qFlags⟩ :=
    slot_receive_gate platform frame pc atFlags
  cases recv : receiveGate flags
  · have toSend : SlotPath allow footprint base entry s receiveCount 132 q := by
      simpa only [recv, Bool.false_eq_true, if_false] using receivePath
    obtain ⟨u, sendPath, uFlags⟩ := slot_send_gate platform toSend.frame toSend.pc qFlags
    cases reset : sendReset flags
    · have toData : SlotPath allow footprint base entry s (receiveCount + 3) 144 u := by
        simpa only [reset, Bool.false_eq_true, if_false] using toSend.append sendPath
      have connReg := (toData.regs.scan .x11 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans atConn
      obtain ⟨n, t, dataBound, dataPath⟩ := slot_strict_data platform toData.frame toData.pc
        (toData.regs.slot.trans atSlot) connReg uFlags reads
      refine ⟨receiveCount + 3 + n, t, by omega, ?_⟩
      simpa only [strictGate, recv, reset, Bool.not_false, Bool.true_and, Bool.false_or]
        using toData.append dataPath
    · refine ⟨receiveCount + 3, u, by omega, ?_⟩
      simpa only [reset, strictGate, recv, Bool.not_true, Bool.false_and, Bool.false_or, slotExit,
        if_true, Bool.false_eq_true, if_false] using toSend.append sendPath
  · refine ⟨receiveCount, q, by omega, ?_⟩
    simpa only [strictGate, recv, Bool.true_or, slotExit, if_true] using receivePath

def liveSlotDecision (mapping : LinuxMapping) (conn slot mode : Address) : Bool :=
  let flags := mappedBytes mapping (slot + 48) 8
  flags &&& 0x600 != 0 ||
    if mode = 0 then heuristicGate flags (mappedBytes mapping (slot + 128) 1)
      (mappedBytes mapping (slot + 104) 8) (mappedBytes mapping (slot + 96) 8)
    else strictGate mapping conn slot flags

/-- Dispatch an occupied slot through its common reset/stop checks and the
appropriate mode. Both modes return to the same next-index or pending edge. -/
theorem slot_decision {mapping : LinuxMapping} {footprint : Nat → Prop}
    {base conn slot mode : Address} {entry s : RAMMachine}
    (platform : PrefixPlatform allow mapping footprint base entry)
    (frame : BodyFrame footprint entry s) (pc : s.regs.get? .PC = some (address base 100))
    (atSlot : s.regs.get? .x6 = some slot) (atConn : s.regs.get? .x11 = some conn)
    (atMode : s.regs.get? .x12 = some mode) (reads : SlotReads allow mapping footprint entry conn slot) :
    ∃ n t, n ≤ 26 ∧ SlotPath allow footprint base entry s n (slotExit (liveSlotDecision mapping conn slot mode)) t := by
  let flags := mappedBytes mapping (slot + 48) 8
  let masked := flags &&& 0x600
  let special := masked != 0
  have readFlags := slot_loadword platform frame pc (by decide) (r 6) (r 7) .x7 48
    (Or.inl rfl) rfl (source6 atSlot) (stage_read6 atSlot) (reads.flags _ (stageBodyFrame frame)) flags rfl
  let q0 := linearWrite base s 100 .x7 flags
  have maskEffect : (executeSite (instructionAt 104)).run (staged base q0 104) =
      .ok (.Retire_Success ()) (put (staged base q0 104) .x16 masked) := by
    change (execute_ITYPE 1536 (r 7) (r 16) .ANDI).run (staged base q0 104) = _
    exact andi_effect _ _ _ _ (stage_read7 (linearWrite_value _ _ _ _ _ (by decide))) rfl
  have mask := slot_write platform readFlags.frame (off := 104) readFlags.pc (by decide) .x16 masked
    (Or.inr (Or.inl rfl)) maskEffect
  let q1 := linearWrite base q0 104 .x16 masked
  have gate := slot_branchZero platform mask.frame (off := 108) (target := 252) mask.pc
    (by decide) (by decide) 144 (r 16) masked .BNE special rfl (Or.inr rfl)
    (by decide) (stage_read16 (linearWrite_value _ _ _ _ _ (by decide))) rfl
  let q2 := routed base q1 108 252 special
  have throughGate := (readFlags.append mask).append gate
  have q2Flags : q2.regs.get? .x7 = some flags :=
    (routed_reg _ _ _ _ _ _ (by decide) (by decide)).trans
      ((linearWrite_reg _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        (linearWrite_value _ _ _ _ _ (by decide)))
  cases direct : special
  · have toMode : SlotPath allow footprint base entry s 3 112 q2 := by
      simpa only [q2, direct, Bool.false_eq_true, if_false] using throughGate
    have q2Mode := (toMode.regs.scan .x12 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans atMode
    let pig := mode == 0
    have selection := slot_branchZero platform toMode.frame (off := 112) (target := 208) toMode.pc
      (by decide) (by decide) 96 (r 12) mode .BEQ pig rfl (Or.inl rfl) (by decide) (stage_read12 q2Mode) rfl
    let q3 := routed base q2 112 208 pig
    have throughMode := toMode.append selection
    have q3Flags : q3.regs.get? .x7 = some flags :=
      (routed_reg _ _ _ _ _ _ (by decide) (by decide)).trans q2Flags
    have q3Slot : q3.regs.get? .x6 = some slot := throughMode.regs.slot.trans atSlot
    by_cases heuristic : mode = 0
    · have pigYes : pig = true := beq_iff_eq.mpr heuristic
      have start : SlotPath allow footprint base entry s 4 208 q3 := by
        simpa only [q3, pigYes, if_true] using throughMode
      obtain ⟨n, t, bound, result⟩ := slot_heuristic platform start.frame start.pc q3Slot q3Flags reads
      refine ⟨4 + n, t, by omega, ?_⟩
      have decision : liveSlotDecision mapping conn slot mode =
          heuristicGate flags (mappedBytes mapping (slot + 128) 1)
            (mappedBytes mapping (slot + 104) 8) (mappedBytes mapping (slot + 96) 8) := by
        change (special || (if mode = 0 then _ else _)) = _
        simp only [direct, if_pos heuristic, Bool.false_or] <;> rfl
      simpa only [decision] using start.append result
    · have pigNo : pig = false := beq_eq_false_iff_ne.mpr heuristic
      have start : SlotPath allow footprint base entry s 4 114 q3 := by
        simpa only [q3, pigNo, Bool.false_eq_true, if_false] using throughMode
      have q3Conn := (start.regs.scan .x11 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans atConn
      obtain ⟨n, t, bound, result⟩ := slot_strict platform start.frame start.pc q3Slot q3Conn q3Flags reads
      refine ⟨4 + n, t, by omega, ?_⟩
      have decision : liveSlotDecision mapping conn slot mode = strictGate mapping conn slot flags := by
        change (special || (if mode = 0 then _ else _)) = _
        simp only [direct, if_neg heuristic, Bool.false_or] <;> rfl
      simpa only [decision] using start.append result
  · have decision : liveSlotDecision mapping conn slot mode = true := by
      change (special || _) = true
      simp only [direct, Bool.true_or]
    exact ⟨3, q2, by decide, by simpa only [q2, decision, slotExit, direct, if_true] using throughGate⟩

end Quic.AppPending.RISCV64

#print axioms Quic.AppPending.RISCV64.slot_decision
