import Proofs.QuicConnFindARM64Fetch
import Proofs.QuicConnFindContract
import Proofs.QuicRd8ARM64
import Proofs.QuicPersistentCongestionARM64Steps

namespace Quic.ConnFind.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract Registered
open Quic.Rd8.ARM64 (stableCell stableAll)
open Quic.PersistentCongestion.ARM64 (load_word store_word compare_inst compare_carry cmpFlags)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 1048576
set_option maxHeartbeats 7000000

private theorem wordByte (m : Memory) (p w : Address) (i : Nat) (hi : i < 8) :
    (m.write64 p w).read8 (p + BitVec.ofNat 64 i) = (w >>> (8 * i)).setWidth 8 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Memory.write64, Memory.write8, Memory.read8, BitVec.extractLsb'] <;> rfl


private theorem unique {base target : Word} {s a b : State} {left right : List Registered.TraceEvent}
    (ha : Fetched (program base) target s left a) (hb : Fetched (program base) target s right b) :
    a = b ∧ left = right := by
  induction ha generalizing right b with
  | done s pc => cases hb with
    | done => exact ⟨rfl, rfl⟩
    | next _ separate => exact (separate pc).elim
  | next _ separate instruction _ ih =>
    cases hb with
    | done _ pc => exact (separate pc).elim
    | next _ _ other remaining =>
      cases Option.some.inj (instruction.symm.trans other)
      obtain ⟨rfl, rfl⟩ := ih remaining
      exact ⟨rfl, rfl⟩

private theorem subCarry (x y : Word) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  calc
    1#64 + (~~~y + x) = (1#64 + ~~~y) + x := (BitVec.add_assoc _ _ _).symm
    _ = x + (1#64 + ~~~y) := BitVec.add_comm _ _
    _ = x + (~~~y + 1#64) := congrArg (fun w => x + w) (BitVec.add_comm _ _)

private theorem flagsEq (x y : Word) :
    (AddWithCarry64 x (~~~y) true).2 = cmpFlags x y := rfl

private theorem compareZero (x y : Word) :
    (cmpFlags x y).z = decide (x = y) := by
  change (((AddWithCarry64 x (~~~y) true).1) == 0) = _
  rw [subCarry]
  have zero : x - y = 0#64 ↔ x = y := by
    rw [BitVec.toNat_eq (x := x-y), BitVec.toNat_eq (x := x), BitVec.toNat_sub]
    change (2^64 - y.toNat + x.toNat) % 2^64 = 0 ↔ x.toNat = y.toNat
    have hx := x.isLt
    have hy := y.isLt
    omega
  exact Bool.eq_iff_iff.mpr (by simpa using zero)

private theorem flagsCarry (x y : Word) :
    (cmpFlags x y).c = decide (y.toNat ≤ x.toNat) := compare_carry x y

private theorem andIndex (word : Word) : word &&& 65535#64 = (word.setWidth 16).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have small : word.toNat % (2 ^ 16) < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt small]
  exact Nat.and_two_pow_sub_one_eq_mod word.toNat 16

private theorem compare_imm (prog : Program) (s : State) (reg : BitVec 5) (imm : BitVec 12) :
    prog.evalInst (.addSubImm .W64 .SUBS .xzr (g reg) imm false) s =
      (s.setPState (cmpFlags (s.readReg64 (g reg)) (imm.zeroExtend 64))).advancePC := by
  simp [g, Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.writeReg, State.writeReg64, cmpFlags]

private theorem region_member (r : Region) (valid : r.Valid) (i : Nat) (hi : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  have fits := offset_fits r.base r.size i 1 (kind := .read) valid (by omega) (by decide)
  change r.base.toNat ≤ (r.base + BitVec.ofNat 64 i).toNat ∧
    (r.base + BitVec.ofNat 64 i).toNat + 1 ≤ r.base.toNat + r.size at fits
  exact ⟨fits.1, by omega⟩

/-- All ARM64 platform profiles use the same instruction and data trace. -/
private theorem data_profile (os : OS) (k : Registered.Public) (offset : Nat) :
    data os.profile k offset = data .linuxArm k offset := by
  cases os <;> rfl

private theorem reached_profile (os : OS) (k : Registered.Public) :
    reached os.profile k = reached .linuxArm k := by
  cases os <;> rfl

set_option maxHeartbeats 35000000 in
private theorem replay (os : OS) (load : Load os.profile) (s : State) (e : Entry os load s) :
    ∃ t, (registered os).fetched load s (trace os.profile (key load s)) t ∧
      (registered os).Output s t ∧ (registered os).returned load s t ∧
      (registered os).status t = some 0 := by
  let b := load.actualEntry
  let target := load.actualCall + 4
  have link : s.regs.regs 30#5 = load.actualCall + 4#64 := e.link
  let nVal := s.mem.read64 (len s)
  let wire := s.mem.read64 (cid s)
  let idxVal := (wire.setWidth 16).zeroExtend 64
  let ct := s.mem.read64 (node s + 920)
  let tbl := s.mem.read64 (node s + 912)
  let slotOff := BitVec.ofNat 64 (ConnAt.slotOffset tbl.toNat idxVal.toNat)
  let slot := node s + slotOff
  let used := s.mem.read32 (slot + 4#64)
  let wireSlot := s.mem.read64 (slot + 96#64)
  let phase := s.mem.read64 (slot + 8#64)
  have nodeReg : s.regs.regs 2#5 = node s := rfl
  have slotArithmetic : slotOff = tbl + idxVal * 2520 := by
    simp [slotOff, ConnAt.slotOffset, ConnAt.stride, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_comm]
  have header := e.layout.headerFits
  change ConnAt.tableOffset ≤ size s at header
  have tblRead : s.mem.canRead (node s + 912) 8 = true :=
    e.nodeReadable 912 8 (by simpa [ConnAt.tableOffset] using (show 912 + 8 ≤ size s by
      simp [ConnAt.tableOffset] at header; omega))
  have ctRead : s.mem.canRead (node s + 920) 8 = true :=
    e.nodeReadable 920 8 (by simp [ConnAt.tableOffset] at header; omega)
  have nRead : s.mem.canRead (s.regs.regs 1#5) 8 = true := e.lengthReadable
  have ctRead' : s.mem.canRead (s.regs.regs 2#5 + 920#64) 8 = true := ctRead
  have tblRead' : s.mem.canRead (s.regs.regs 2#5 + 912#64) 8 = true := tblRead
  have canWrite : s.mem.canWrite (s.regs.regs 3#5) 8 = true := e.outputWritable
  have nWord : s.mem.read64 (s.regs.regs 1#5) = nVal := rfl
  have cidWord : s.mem.read64 (s.regs.regs 0#5) = wire := rfl
  have ctWord : s.mem.read64 (s.regs.regs 2#5 + 920#64) = ct := rfl
  have tblWord : s.mem.read64 (s.regs.regs 2#5 + 912#64) = tbl := rfl
  have codeExtent : (Region.mk b 100).Valid := by cases os <;> exact e.layout.codeExtent
  have separate (i j : Nat) (hi : i < 100) (hj : j < 8) :
      b + BitVec.ofNat 64 i ≠ out s + BitVec.ofNat 64 j := by
    intro eq
    have writable := region_member ⟨out s, 8⟩ e.layout.outputExtent j hj
    have executable := region_member ⟨b, 100⟩ codeExtent i hi
    have h := e.layout.outputCode _ writable
    apply h
    rw [← eq]
    cases os <;> exact executable
  have pathLength : (input s).length = nVal := rfl
  have pathCount : (input s).count = ct := rfl
  have normalized (hn : nVal = 8#64) :
      (input s).cid = wire ∧ (input s).index = idxVal.toNat ∧ (input s).offset = slotOff := by
    have hcid : (input s).cid = wire := by
      change (if nVal = 8#64 then wire else 0) = wire
      rw [if_pos hn]
    have hi : (input s).index = idxVal.toNat := by
      rw [Inputs.index, hcid, index_eq]
      have small : wire.toNat % 65536 < 18446744073709551616 := by omega
      simp [idxVal, BitVec.toNat_setWidth, Nat.mod_eq_of_lt small]
    exact ⟨hcid, hi, by simp only [Inputs.offset, hi, slotOff]; rfl⟩
  have slotRead (hi : idxVal.toNat < ct.toNat) (i width : Nat)
      (field : i + width ≤ 104) :
      s.mem.canRead (slot + BitVec.ofNat 64 i) width = true := by
    have tableEnd := e.layout.tableFits
    change ConnAt.tableOffset + ct.toNat * ConnAt.stride ≤ size s at tableEnd
    have tablePosition : tbl.toNat = ConnAt.tableOffset := e.tablePosition
    have room : ConnAt.slotOffset tbl.toNat idxVal.toNat + i + width ≤ size s := by
      simp [ConnAt.slotOffset, tablePosition, ConnAt.stride] at tableEnd ⊢
      omega
    simpa only [slot, slotOff, BitVec.ofNat_add, BitVec.add_assoc] using
      e.nodeReadable (ConnAt.slotOffset tbl.toNat idxVal.toNat + i) width room
  have selected (hn : nVal = 8#64) (hi : idxVal.toNat < ct.toNat) :
      (input s).slot = ⟨used, cidBytes wireSlot, phase⟩ := by
    have hindex := (normalized hn).2.1
    unfold Inputs.slot
    rw [hindex]
    change (if idxVal.toNat < ct.toNat then (⟨used, cidBytes wireSlot, phase⟩ : Slot)
      else ⟨0, cidBytes 0, 0⟩) = _
    rw [if_pos hi]
  have idDecision : (cidBytes wireSlot = cidBytes wire) ↔ wireSlot = wire :=
    ⟨fun h => cidBytes_injective h, congrArg _⟩
  have usedExtended : (used.setWidth 64 = 0#64) ↔ used = 0#32 := by
    constructor
    · intro h
      have low := congrArg (BitVec.setWidth 32) h
      simpa using low
    · intro h
      simp [h]
  let q0 := s
  let q1 := (q0.writeReg64 (g 4) nVal).advancePC
  let q2 := (q1.setPState (cmpFlags nVal 8)).advancePC
  let q3 := q2.advancePC
  let q4 := (q3.writeReg64 (g 4) wire).advancePC
  let q5 := (q4.writeReg64 (g 5) idxVal).advancePC
  let q6 := (q5.writeReg64 (g 6) ct).advancePC
  let q7 := (q6.setPState (cmpFlags idxVal ct)).advancePC
  let q8 := q7.advancePC
  let q9 := (q8.writeReg64 (g 6) tbl).advancePC
  let q10 := (q9.writeReg64 (g 7) 2520).advancePC
  let q11 := (q10.writeReg64 (g 5) slotOff).advancePC
  let q12 := (q11.writeReg64 (g 6) slot).advancePC
  let q13 := (q12.writeReg32 (g 7) used).advancePC
  let q14 := q13.advancePC
  let q15 := (q14.writeReg64 (g 7) wireSlot).advancePC
  let q16 := (q15.setPState (cmpFlags wireSlot wire)).advancePC
  let q17 := q16.advancePC
  let q18 := (q17.writeReg64 (g 7) phase).advancePC
  let q19 := (q18.setPState (cmpFlags phase 5)).advancePC
  let q20 := q19.advancePC
  let q21 := q20.setPC (b + 88)
  let q22success := q21
  have returnDist (i : Nat) (hi : i < 100) : b + BitVec.ofNat 64 i ≠ target :=
    (e.returnSeparate i hi).symm
  by_cases hn : nVal = 8#64
  · by_cases hi : idxVal.toNat < ct.toNat
    · by_cases hu : used = 0#32
      · obtain ⟨hcid, hindex, hoffset⟩ := normalized hn
        have wireRead : s.mem.canRead (s.regs.regs 0#5) 8 = true := e.cidReadable (show (input s).length = 8 from hn)
        have hslot := selected hn hi
        have usedRead : s.mem.canRead (slot + 4#64) 4 = true := slotRead hi 4 4 (by decide)
        have idRead : s.mem.canRead (slot + 96#64) 8 = true := slotRead hi 96 8 (by decide)
        have phaseRead : s.mem.canRead (slot + 8#64) 8 = true := slotRead hi 8 8 (by decide)
        have countLT : ¬ ct.toNat ≤ idxVal.toNat := by omega
        let miss := q13.setPC (b + 84)
        let store := (miss.writeReg64 (g 5) 0).advancePC
        let outWord : Word := 0
        let clear := (store.setMem (s.mem.write64 (out s) outWord)).advancePC
        let ret := (clear.writeReg64 (g 0) 0).advancePC
        let final := ret.setPC target
        have answered : (input s).answer = outWord := by
          rw [answer_eq]
          simp [outWord, pathLength, pathCount, hn, hi, hu, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
        have schedule : reached os.profile (key load s) = [(0,4), (4,4), (8,4), (12,4), (16,4), (20,4), (24,4), (28,4), (32,4), (36,4), (40,4), (44,4), (48,4), (52,4), (84,4), (88,4), (92,4), (96,4)] := by
          rw [reached_profile]
          simp [reached, sites, missAt, path, key, publicView, pathLength, pathCount, hn, hi, hu, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
        have newImage := stableImage outWord e.code separate
        refine ⟨final, ?_, ?_, ?_, rfl⟩
        · change Fetched (program b) target s (trace os.profile (key load s)) final
          simp only [trace, schedule, List.map_cons, List.map_nil]
          refine fetchedAt ⟨0, by decide⟩ (s := (q0 : State)) (t := q1) e.code e.running ?_ (returnDist 0 (by decide)) ?_ ?_ ?_
          next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14]
          next =>
            simp only [data_profile]
            simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
          next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, nRead, tblRead', ctRead', canWrite, hn, hi, hu, wireRead, usedRead, idRead, phaseRead, countLT, len, cid, node, out, nWord, cidWord, ctWord, tblWord]
          refine fetchedAt ⟨1, by decide⟩ (s := (q1 : State)) (t := q2) e.code e.running ?_ (returnDist 4 (by decide)) ?_ ?_ ?_
          next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14]
          next =>
            simp only [data_profile]
            simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
          next =>
            change (program b).evalInst (.addSubImm .W64 .SUBS .xzr (g 4) 8 false) _ = _
            rw [compare_imm]
            simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, nRead, tblRead', ctRead', canWrite, hn, hi, hu, wireRead, usedRead, idRead, phaseRead, countLT]
          refine fetchedAt ⟨2, by decide⟩ (s := (q2 : State)) (t := q3) e.code e.running ?_ (returnDist 8 (by decide)) ?_ ?_ ?_
          next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14]
          next =>
            simp only [data_profile]
            simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
          next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, nRead, tblRead', ctRead', canWrite, hn, hi, hu, wireRead, usedRead, idRead, phaseRead, countLT]
          refine fetchedAt ⟨3, by decide⟩ (s := (q3 : State)) (t := q4) e.code e.running ?_ (returnDist 12 (by decide)) ?_ ?_ ?_
          next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14]
          next =>
            simp only [data_profile]
            simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
          next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, nRead, tblRead', ctRead', canWrite, hn, hi, hu, wireRead, usedRead, idRead, phaseRead, countLT, len, cid, node, out, nWord, cidWord, ctWord, tblWord]
          refine fetchedAt ⟨4, by decide⟩ (s := (q4 : State)) (t := q5) e.code e.running ?_ (returnDist 16 (by decide)) ?_ ?_ ?_
          next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14]
          next =>
            simp only [data_profile]
            simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
          next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, nRead, tblRead', ctRead', canWrite, hn, hi, hu, wireRead, usedRead, idRead, phaseRead, countLT, idxVal]
          refine fetchedAt ⟨5, by decide⟩ (s := (q5 : State)) (t := q6) e.code e.running ?_ (returnDist 20 (by decide)) ?_ ?_ ?_
          next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14]
          next =>
            simp only [data_profile]
            simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
          next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, nRead, tblRead', ctRead', canWrite, hn, hi, hu, wireRead, usedRead, idRead, phaseRead, countLT, len, cid, node, out, nWord, cidWord, ctWord, tblWord]
          refine fetchedAt ⟨6, by decide⟩ (s := (q6 : State)) (t := q7) e.code e.running ?_ (returnDist 24 (by decide)) ?_ ?_ ?_
          next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14]
          next =>
            simp only [data_profile]
            simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
          next =>
            change (program b).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 6) .LSL 0) _ = _
            rw [compare_inst]
            simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, nRead, tblRead', ctRead', canWrite, hn, hi, hu, wireRead, usedRead, idRead, phaseRead, countLT]
          refine fetchedAt ⟨7, by decide⟩ (s := (q7 : State)) (t := q8) e.code e.running ?_ (returnDist 28 (by decide)) ?_ ?_ ?_
          next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14]
          next =>
            simp only [data_profile]
            simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
          next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, nRead, tblRead', ctRead', canWrite, hn, hi, hu, wireRead, usedRead, idRead, phaseRead, countLT]
          refine fetchedAt ⟨8, by decide⟩ (s := (q8 : State)) (t := q9) e.code e.running ?_ (returnDist 32 (by decide)) ?_ ?_ ?_
          next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14]
          next =>
            simp only [data_profile]
            simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
          next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, nRead, tblRead', ctRead', canWrite, hn, hi, hu, wireRead, usedRead, idRead, phaseRead, countLT, len, cid, node, out, nWord, cidWord, ctWord, tblWord]
          refine fetchedAt ⟨9, by decide⟩ (s := (q9 : State)) (t := q10) e.code e.running ?_ (returnDist 36 (by decide)) ?_ ?_ ?_
          next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14]
          next =>
            simp only [data_profile]
            simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
          next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, nRead, tblRead', ctRead', canWrite, hn, hi, hu, wireRead, usedRead, idRead, phaseRead, countLT]
          refine fetchedAt ⟨10, by decide⟩ (s := (q10 : State)) (t := q11) e.code e.running ?_ (returnDist 40 (by decide)) ?_ ?_ ?_
          next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14]
          next =>
            simp only [data_profile]
            simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
          next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, nRead, tblRead', ctRead', canWrite, hn, hi, hu, wireRead, usedRead, idRead, phaseRead, countLT, slotArithmetic]
          refine fetchedAt ⟨11, by decide⟩ (s := (q11 : State)) (t := q12) e.code e.running ?_ (returnDist 44 (by decide)) ?_ ?_ ?_
          next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14]
          next =>
            simp only [data_profile]
            simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
          next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, nRead, tblRead', ctRead', canWrite, hn, hi, hu, wireRead, usedRead, idRead, phaseRead, countLT, slot, Quic.PersistentCongestion.ARM64.add_result] <;> rfl
          refine fetchedAt ⟨12, by decide⟩ (s := (q12 : State)) (t := q13) e.code e.running ?_ (returnDist 48 (by decide)) ?_ ?_ ?_
          next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14]
          next =>
            simp only [data_profile]
            simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
          next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, nRead, tblRead', ctRead', canWrite, hn, hi, hu, wireRead, usedRead, idRead, phaseRead, countLT, used, wireSlot, phase]
          refine fetchedAt ⟨13, by decide⟩ (s := (q13 : State)) (t := miss) e.code e.running ?_ (returnDist 52 (by decide)) ?_ ?_ ?_
          next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, miss, store, clear, ret, final, outWord]
          next =>
            simp only [data_profile]
            simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, miss, store, clear, ret, final, outWord, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
          next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, miss, store, clear, ret, final, outWord, nRead, tblRead', ctRead', canWrite, hn, hi, hu, wireRead, usedRead, idRead, phaseRead, countLT]
          refine fetchedAt ⟨21, by decide⟩ (s := (miss : State)) (t := store) e.code e.running ?_ (returnDist 84 (by decide)) ?_ ?_ ?_
          next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, miss, store, clear, ret, final, outWord]
          next =>
            simp only [data_profile]
            simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, miss, store, clear, ret, final, outWord, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
          next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, miss, store, clear, ret, final, outWord, nRead, tblRead', ctRead', canWrite, hn, hi, hu, wireRead, usedRead, idRead, phaseRead, countLT]
          refine fetchedAt ⟨22, by decide⟩ (s := (store : State)) (t := clear) e.code e.running ?_ (returnDist 88 (by decide)) ?_ ?_ ?_
          next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, miss, store, clear, ret, final, outWord]
          next =>
            simp only [data_profile]
            simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, miss, store, clear, ret, final, outWord, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
          next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, miss, store, clear, ret, final, outWord, nRead, tblRead', ctRead', canWrite, hn, hi, hu, wireRead, usedRead, idRead, phaseRead, countLT, len, cid, node, out, nWord, cidWord, ctWord, tblWord]
          refine fetchedAt ⟨23, by decide⟩ (s := (clear : State)) (t := ret) newImage e.running ?_ (returnDist 92 (by decide)) ?_ ?_ ?_
          next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, miss, store, clear, ret, final, outWord]
          next =>
            simp only [data_profile]
            simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, miss, store, clear, ret, final, outWord, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
          next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, miss, store, clear, ret, final, outWord, nRead, tblRead', ctRead', canWrite, hn, hi, hu, wireRead, usedRead, idRead, phaseRead, countLT]
          refine fetchedAt ⟨24, by decide⟩ (s := (ret : State)) (t := final) newImage e.running ?_ (returnDist 96 (by decide)) ?_ ?_ ?_
          next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, miss, store, clear, ret, final, outWord]
          next =>
            simp only [data_profile]
            simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, miss, store, clear, ret, final, outWord, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
          next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, miss, store, clear, ret, final, outWord, nRead, tblRead', ctRead', canWrite, hn, hi, hu, wireRead, usedRead, idRead, phaseRead, countLT]
          exact .done _ rfl
        · simp only [Machine.Output, registered]
          rw [answered]
          refine ⟨rfl, ?_, ?_⟩
          · intro addr apart
            change (s.mem.write64 (out s) outWord).read8 addr = s.mem.read8 addr
            simp only [Memory.read8, stableCell s.mem (out s) addr outWord apart]
          · intro i hi
            exact congrArg some (wordByte s.mem (out s) outWord i hi)
        · refine ⟨rfl, rfl, e.running, ?_, rfl⟩
          intro i not0 not4 not5 not6 not7
          change i ≠ 0#5 at not0
          change i ≠ 4#5 at not4
          change i ≠ 5#5 at not5
          change i ≠ 6#5 at not6
          change i ≠ 7#5 at not7
          simp [g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, miss, store, clear, ret, final, not0, not4, not5, not6, not7, Ne.symm not0, Ne.symm not4, Ne.symm not5, Ne.symm not6, Ne.symm not7]
      · by_cases hm : wireSlot = wire
        · by_cases hd : phase = 5#64
          · obtain ⟨hcid, hindex, hoffset⟩ := normalized hn
            have wireRead : s.mem.canRead (s.regs.regs 0#5) 8 = true := e.cidReadable (show (input s).length = 8 from hn)
            have hslot := selected hn hi
            have usedRead : s.mem.canRead (slot + 4#64) 4 = true := slotRead hi 4 4 (by decide)
            have idRead : s.mem.canRead (slot + 96#64) 8 = true := slotRead hi 96 8 (by decide)
            have phaseRead : s.mem.canRead (slot + 8#64) 8 = true := slotRead hi 8 8 (by decide)
            have countLT : ¬ ct.toNat ≤ idxVal.toNat := by omega
            let miss := q19.setPC (b + 84)
            let store := (miss.writeReg64 (g 5) 0).advancePC
            let outWord : Word := 0
            let clear := (store.setMem (s.mem.write64 (out s) outWord)).advancePC
            let ret := (clear.writeReg64 (g 0) 0).advancePC
            let final := ret.setPC target
            have answered : (input s).answer = outWord := by
              rw [answer_eq]
              simp [outWord, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
            have schedule : reached os.profile (key load s) = [(0,4), (4,4), (8,4), (12,4), (16,4), (20,4), (24,4), (28,4), (32,4), (36,4), (40,4), (44,4), (48,4), (52,4), (56,4), (60,4), (64,4), (68,4), (72,4), (76,4), (84,4), (88,4), (92,4), (96,4)] := by
              rw [reached_profile]
              simp [reached, sites, missAt, path, key, publicView, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
            have newImage := stableImage outWord e.code separate
            refine ⟨final, ?_, ?_, ?_, rfl⟩
            · change Fetched (program b) target s (trace os.profile (key load s)) final
              simp only [trace, schedule, List.map_cons, List.map_nil]
              refine fetchedAt ⟨0, by decide⟩ (s := (q0 : State)) (t := q1) e.code e.running ?_ (returnDist 0 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT, len, cid, node, out, nWord, cidWord, ctWord, tblWord]
              refine fetchedAt ⟨1, by decide⟩ (s := (q1 : State)) (t := q2) e.code e.running ?_ (returnDist 4 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next =>
                change (program b).evalInst (.addSubImm .W64 .SUBS .xzr (g 4) 8 false) _ = _
                rw [compare_imm]
                simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT]
              refine fetchedAt ⟨2, by decide⟩ (s := (q2 : State)) (t := q3) e.code e.running ?_ (returnDist 8 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT]
              refine fetchedAt ⟨3, by decide⟩ (s := (q3 : State)) (t := q4) e.code e.running ?_ (returnDist 12 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT, len, cid, node, out, nWord, cidWord, ctWord, tblWord]
              refine fetchedAt ⟨4, by decide⟩ (s := (q4 : State)) (t := q5) e.code e.running ?_ (returnDist 16 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT, idxVal]
              refine fetchedAt ⟨5, by decide⟩ (s := (q5 : State)) (t := q6) e.code e.running ?_ (returnDist 20 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT, len, cid, node, out, nWord, cidWord, ctWord, tblWord]
              refine fetchedAt ⟨6, by decide⟩ (s := (q6 : State)) (t := q7) e.code e.running ?_ (returnDist 24 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next =>
                change (program b).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 6) .LSL 0) _ = _
                rw [compare_inst]
                simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT]
              refine fetchedAt ⟨7, by decide⟩ (s := (q7 : State)) (t := q8) e.code e.running ?_ (returnDist 28 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT]
              refine fetchedAt ⟨8, by decide⟩ (s := (q8 : State)) (t := q9) e.code e.running ?_ (returnDist 32 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT, len, cid, node, out, nWord, cidWord, ctWord, tblWord]
              refine fetchedAt ⟨9, by decide⟩ (s := (q9 : State)) (t := q10) e.code e.running ?_ (returnDist 36 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT]
              refine fetchedAt ⟨10, by decide⟩ (s := (q10 : State)) (t := q11) e.code e.running ?_ (returnDist 40 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT, slotArithmetic]
              refine fetchedAt ⟨11, by decide⟩ (s := (q11 : State)) (t := q12) e.code e.running ?_ (returnDist 44 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT, slot, Quic.PersistentCongestion.ARM64.add_result] <;> rfl
              refine fetchedAt ⟨12, by decide⟩ (s := (q12 : State)) (t := q13) e.code e.running ?_ (returnDist 48 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT, used, wireSlot, phase]
              refine fetchedAt ⟨13, by decide⟩ (s := (q13 : State)) (t := q14) e.code e.running ?_ (returnDist 52 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, usedExtended, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT]
              refine fetchedAt ⟨14, by decide⟩ (s := (q14 : State)) (t := q15) e.code e.running ?_ (returnDist 56 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT, used, wireSlot, phase]
              refine fetchedAt ⟨15, by decide⟩ (s := (q15 : State)) (t := q16) e.code e.running ?_ (returnDist 60 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next =>
                change (program b).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 4) .LSL 0) _ = _
                rw [compare_inst]
                simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT]
              refine fetchedAt ⟨16, by decide⟩ (s := (q16 : State)) (t := q17) e.code e.running ?_ (returnDist 64 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT]
              refine fetchedAt ⟨17, by decide⟩ (s := (q17 : State)) (t := q18) e.code e.running ?_ (returnDist 68 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT, used, wireSlot, phase]
              refine fetchedAt ⟨18, by decide⟩ (s := (q18 : State)) (t := q19) e.code e.running ?_ (returnDist 72 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next =>
                change (program b).evalInst (.addSubImm .W64 .SUBS .xzr (g 7) 5 false) _ = _
                rw [compare_imm]
                simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT]
              refine fetchedAt ⟨19, by decide⟩ (s := (q19 : State)) (t := miss) e.code e.running ?_ (returnDist 76 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, miss, store, clear, ret, final, outWord]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, miss, store, clear, ret, final, outWord, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, miss, store, clear, ret, final, outWord, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT]
              refine fetchedAt ⟨21, by decide⟩ (s := (miss : State)) (t := store) e.code e.running ?_ (returnDist 84 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, miss, store, clear, ret, final, outWord]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, miss, store, clear, ret, final, outWord, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, miss, store, clear, ret, final, outWord, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT]
              refine fetchedAt ⟨22, by decide⟩ (s := (store : State)) (t := clear) e.code e.running ?_ (returnDist 88 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, miss, store, clear, ret, final, outWord]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, miss, store, clear, ret, final, outWord, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, miss, store, clear, ret, final, outWord, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT, len, cid, node, out, nWord, cidWord, ctWord, tblWord]
              refine fetchedAt ⟨23, by decide⟩ (s := (clear : State)) (t := ret) newImage e.running ?_ (returnDist 92 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, miss, store, clear, ret, final, outWord]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, miss, store, clear, ret, final, outWord, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, miss, store, clear, ret, final, outWord, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT]
              refine fetchedAt ⟨24, by decide⟩ (s := (ret : State)) (t := final) newImage e.running ?_ (returnDist 96 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, miss, store, clear, ret, final, outWord]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, miss, store, clear, ret, final, outWord, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, miss, store, clear, ret, final, outWord, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT]
              exact .done _ rfl
            · simp only [Machine.Output, registered]
              rw [answered]
              refine ⟨rfl, ?_, ?_⟩
              · intro addr apart
                change (s.mem.write64 (out s) outWord).read8 addr = s.mem.read8 addr
                simp only [Memory.read8, stableCell s.mem (out s) addr outWord apart]
              · intro i hi
                exact congrArg some (wordByte s.mem (out s) outWord i hi)
            · refine ⟨rfl, rfl, e.running, ?_, rfl⟩
              intro i not0 not4 not5 not6 not7
              change i ≠ 0#5 at not0
              change i ≠ 4#5 at not4
              change i ≠ 5#5 at not5
              change i ≠ 6#5 at not6
              change i ≠ 7#5 at not7
              simp [g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, miss, store, clear, ret, final, not0, not4, not5, not6, not7, Ne.symm not0, Ne.symm not4, Ne.symm not5, Ne.symm not6, Ne.symm not7]
          · obtain ⟨hcid, hindex, hoffset⟩ := normalized hn
            have wireRead : s.mem.canRead (s.regs.regs 0#5) 8 = true := e.cidReadable (show (input s).length = 8 from hn)
            have hslot := selected hn hi
            have usedRead : s.mem.canRead (slot + 4#64) 4 = true := slotRead hi 4 4 (by decide)
            have idRead : s.mem.canRead (slot + 96#64) 8 = true := slotRead hi 96 8 (by decide)
            have phaseRead : s.mem.canRead (slot + 8#64) 8 = true := slotRead hi 8 8 (by decide)
            have countLT : ¬ ct.toNat ≤ idxVal.toNat := by omega
            let store := q22success
            let outWord := slotOff
            let clear := (store.setMem (s.mem.write64 (out s) outWord)).advancePC
            let ret := (clear.writeReg64 (g 0) 0).advancePC
            let final := ret.setPC target
            have answered : (input s).answer = outWord := by
              rw [answer_eq]
              simp [outWord, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
            have schedule : reached os.profile (key load s) = [(0,4), (4,4), (8,4), (12,4), (16,4), (20,4), (24,4), (28,4), (32,4), (36,4), (40,4), (44,4), (48,4), (52,4), (56,4), (60,4), (64,4), (68,4), (72,4), (76,4), (80,4), (88,4), (92,4), (96,4)] := by
              rw [reached_profile]
              simp [reached, sites, missAt, path, key, publicView, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
            have newImage := stableImage outWord e.code separate
            refine ⟨final, ?_, ?_, ?_, rfl⟩
            · change Fetched (program b) target s (trace os.profile (key load s)) final
              simp only [trace, schedule, List.map_cons, List.map_nil]
              refine fetchedAt ⟨0, by decide⟩ (s := (q0 : State)) (t := q1) e.code e.running ?_ (returnDist 0 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT, len, cid, node, out, nWord, cidWord, ctWord, tblWord]
              refine fetchedAt ⟨1, by decide⟩ (s := (q1 : State)) (t := q2) e.code e.running ?_ (returnDist 4 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next =>
                change (program b).evalInst (.addSubImm .W64 .SUBS .xzr (g 4) 8 false) _ = _
                rw [compare_imm]
                simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT]
              refine fetchedAt ⟨2, by decide⟩ (s := (q2 : State)) (t := q3) e.code e.running ?_ (returnDist 8 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT]
              refine fetchedAt ⟨3, by decide⟩ (s := (q3 : State)) (t := q4) e.code e.running ?_ (returnDist 12 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT, len, cid, node, out, nWord, cidWord, ctWord, tblWord]
              refine fetchedAt ⟨4, by decide⟩ (s := (q4 : State)) (t := q5) e.code e.running ?_ (returnDist 16 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT, idxVal]
              refine fetchedAt ⟨5, by decide⟩ (s := (q5 : State)) (t := q6) e.code e.running ?_ (returnDist 20 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT, len, cid, node, out, nWord, cidWord, ctWord, tblWord]
              refine fetchedAt ⟨6, by decide⟩ (s := (q6 : State)) (t := q7) e.code e.running ?_ (returnDist 24 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next =>
                change (program b).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 6) .LSL 0) _ = _
                rw [compare_inst]
                simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT]
              refine fetchedAt ⟨7, by decide⟩ (s := (q7 : State)) (t := q8) e.code e.running ?_ (returnDist 28 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT]
              refine fetchedAt ⟨8, by decide⟩ (s := (q8 : State)) (t := q9) e.code e.running ?_ (returnDist 32 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT, len, cid, node, out, nWord, cidWord, ctWord, tblWord]
              refine fetchedAt ⟨9, by decide⟩ (s := (q9 : State)) (t := q10) e.code e.running ?_ (returnDist 36 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT]
              refine fetchedAt ⟨10, by decide⟩ (s := (q10 : State)) (t := q11) e.code e.running ?_ (returnDist 40 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT, slotArithmetic]
              refine fetchedAt ⟨11, by decide⟩ (s := (q11 : State)) (t := q12) e.code e.running ?_ (returnDist 44 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT, slot, Quic.PersistentCongestion.ARM64.add_result] <;> rfl
              refine fetchedAt ⟨12, by decide⟩ (s := (q12 : State)) (t := q13) e.code e.running ?_ (returnDist 48 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT, used, wireSlot, phase]
              refine fetchedAt ⟨13, by decide⟩ (s := (q13 : State)) (t := q14) e.code e.running ?_ (returnDist 52 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, usedExtended, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT]
              refine fetchedAt ⟨14, by decide⟩ (s := (q14 : State)) (t := q15) e.code e.running ?_ (returnDist 56 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT, used, wireSlot, phase]
              refine fetchedAt ⟨15, by decide⟩ (s := (q15 : State)) (t := q16) e.code e.running ?_ (returnDist 60 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next =>
                change (program b).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 4) .LSL 0) _ = _
                rw [compare_inst]
                simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT]
              refine fetchedAt ⟨16, by decide⟩ (s := (q16 : State)) (t := q17) e.code e.running ?_ (returnDist 64 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT]
              refine fetchedAt ⟨17, by decide⟩ (s := (q17 : State)) (t := q18) e.code e.running ?_ (returnDist 68 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT, used, wireSlot, phase]
              refine fetchedAt ⟨18, by decide⟩ (s := (q18 : State)) (t := q19) e.code e.running ?_ (returnDist 72 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next =>
                change (program b).evalInst (.addSubImm .W64 .SUBS .xzr (g 7) 5 false) _ = _
                rw [compare_imm]
                simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT]
              refine fetchedAt ⟨19, by decide⟩ (s := (q19 : State)) (t := q20) e.code e.running ?_ (returnDist 76 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT]
              refine fetchedAt ⟨20, by decide⟩ (s := (q20 : State)) (t := store) e.code e.running ?_ (returnDist 80 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22success, store, clear, ret, final, outWord]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22success, store, clear, ret, final, outWord, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22success, store, clear, ret, final, outWord, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT]
              refine fetchedAt ⟨22, by decide⟩ (s := (store : State)) (t := clear) e.code e.running ?_ (returnDist 88 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22success, store, clear, ret, final, outWord]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22success, store, clear, ret, final, outWord, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22success, store, clear, ret, final, outWord, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT, len, cid, node, out, nWord, cidWord, ctWord, tblWord]
              refine fetchedAt ⟨23, by decide⟩ (s := (clear : State)) (t := ret) newImage e.running ?_ (returnDist 92 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22success, store, clear, ret, final, outWord]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22success, store, clear, ret, final, outWord, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22success, store, clear, ret, final, outWord, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT]
              refine fetchedAt ⟨24, by decide⟩ (s := (ret : State)) (t := final) newImage e.running ?_ (returnDist 96 (by decide)) ?_ ?_ ?_
              next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22success, store, clear, ret, final, outWord]
              next =>
                simp only [data_profile]
                simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22success, store, clear, ret, final, outWord, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hd, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
              next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22success, store, clear, ret, final, outWord, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, hd, wireRead, usedRead, idRead, phaseRead, countLT]
              exact .done _ rfl
            · simp only [Machine.Output, registered]
              rw [answered]
              refine ⟨rfl, ?_, ?_⟩
              · intro addr apart
                change (s.mem.write64 (out s) outWord).read8 addr = s.mem.read8 addr
                simp only [Memory.read8, stableCell s.mem (out s) addr outWord apart]
              · intro i hi
                exact congrArg some (wordByte s.mem (out s) outWord i hi)
            · refine ⟨rfl, rfl, e.running, ?_, rfl⟩
              intro i not0 not4 not5 not6 not7
              change i ≠ 0#5 at not0
              change i ≠ 4#5 at not4
              change i ≠ 5#5 at not5
              change i ≠ 6#5 at not6
              change i ≠ 7#5 at not7
              simp [g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22success, store, clear, ret, final, not0, not4, not5, not6, not7, Ne.symm not0, Ne.symm not4, Ne.symm not5, Ne.symm not6, Ne.symm not7]
        · obtain ⟨hcid, hindex, hoffset⟩ := normalized hn
          have wireRead : s.mem.canRead (s.regs.regs 0#5) 8 = true := e.cidReadable (show (input s).length = 8 from hn)
          have hslot := selected hn hi
          have usedRead : s.mem.canRead (slot + 4#64) 4 = true := slotRead hi 4 4 (by decide)
          have idRead : s.mem.canRead (slot + 96#64) 8 = true := slotRead hi 96 8 (by decide)
          have phaseRead : s.mem.canRead (slot + 8#64) 8 = true := slotRead hi 8 8 (by decide)
          have countLT : ¬ ct.toNat ≤ idxVal.toNat := by omega
          let miss := q16.setPC (b + 84)
          let store := (miss.writeReg64 (g 5) 0).advancePC
          let outWord : Word := 0
          let clear := (store.setMem (s.mem.write64 (out s) outWord)).advancePC
          let ret := (clear.writeReg64 (g 0) 0).advancePC
          let final := ret.setPC target
          have answered : (input s).answer = outWord := by
            rw [answer_eq]
            simp [outWord, pathLength, pathCount, hn, hi, hu, hm, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
          have schedule : reached os.profile (key load s) = [(0,4), (4,4), (8,4), (12,4), (16,4), (20,4), (24,4), (28,4), (32,4), (36,4), (40,4), (44,4), (48,4), (52,4), (56,4), (60,4), (64,4), (84,4), (88,4), (92,4), (96,4)] := by
            rw [reached_profile]
            simp [reached, sites, missAt, path, key, publicView, pathLength, pathCount, hn, hi, hu, hm, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
          have newImage := stableImage outWord e.code separate
          refine ⟨final, ?_, ?_, ?_, rfl⟩
          · change Fetched (program b) target s (trace os.profile (key load s)) final
            simp only [trace, schedule, List.map_cons, List.map_nil]
            refine fetchedAt ⟨0, by decide⟩ (s := (q0 : State)) (t := q1) e.code e.running ?_ (returnDist 0 (by decide)) ?_ ?_ ?_
            next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]
            next =>
              simp only [data_profile]
              simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
            next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, wireRead, usedRead, idRead, phaseRead, countLT, len, cid, node, out, nWord, cidWord, ctWord, tblWord]
            refine fetchedAt ⟨1, by decide⟩ (s := (q1 : State)) (t := q2) e.code e.running ?_ (returnDist 4 (by decide)) ?_ ?_ ?_
            next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]
            next =>
              simp only [data_profile]
              simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
            next =>
              change (program b).evalInst (.addSubImm .W64 .SUBS .xzr (g 4) 8 false) _ = _
              rw [compare_imm]
              simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, wireRead, usedRead, idRead, phaseRead, countLT]
            refine fetchedAt ⟨2, by decide⟩ (s := (q2 : State)) (t := q3) e.code e.running ?_ (returnDist 8 (by decide)) ?_ ?_ ?_
            next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]
            next =>
              simp only [data_profile]
              simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
            next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, wireRead, usedRead, idRead, phaseRead, countLT]
            refine fetchedAt ⟨3, by decide⟩ (s := (q3 : State)) (t := q4) e.code e.running ?_ (returnDist 12 (by decide)) ?_ ?_ ?_
            next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]
            next =>
              simp only [data_profile]
              simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
            next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, wireRead, usedRead, idRead, phaseRead, countLT, len, cid, node, out, nWord, cidWord, ctWord, tblWord]
            refine fetchedAt ⟨4, by decide⟩ (s := (q4 : State)) (t := q5) e.code e.running ?_ (returnDist 16 (by decide)) ?_ ?_ ?_
            next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]
            next =>
              simp only [data_profile]
              simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
            next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, wireRead, usedRead, idRead, phaseRead, countLT, idxVal]
            refine fetchedAt ⟨5, by decide⟩ (s := (q5 : State)) (t := q6) e.code e.running ?_ (returnDist 20 (by decide)) ?_ ?_ ?_
            next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]
            next =>
              simp only [data_profile]
              simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
            next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, wireRead, usedRead, idRead, phaseRead, countLT, len, cid, node, out, nWord, cidWord, ctWord, tblWord]
            refine fetchedAt ⟨6, by decide⟩ (s := (q6 : State)) (t := q7) e.code e.running ?_ (returnDist 24 (by decide)) ?_ ?_ ?_
            next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]
            next =>
              simp only [data_profile]
              simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
            next =>
              change (program b).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 6) .LSL 0) _ = _
              rw [compare_inst]
              simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, wireRead, usedRead, idRead, phaseRead, countLT]
            refine fetchedAt ⟨7, by decide⟩ (s := (q7 : State)) (t := q8) e.code e.running ?_ (returnDist 28 (by decide)) ?_ ?_ ?_
            next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]
            next =>
              simp only [data_profile]
              simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
            next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, wireRead, usedRead, idRead, phaseRead, countLT]
            refine fetchedAt ⟨8, by decide⟩ (s := (q8 : State)) (t := q9) e.code e.running ?_ (returnDist 32 (by decide)) ?_ ?_ ?_
            next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]
            next =>
              simp only [data_profile]
              simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
            next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, wireRead, usedRead, idRead, phaseRead, countLT, len, cid, node, out, nWord, cidWord, ctWord, tblWord]
            refine fetchedAt ⟨9, by decide⟩ (s := (q9 : State)) (t := q10) e.code e.running ?_ (returnDist 36 (by decide)) ?_ ?_ ?_
            next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]
            next =>
              simp only [data_profile]
              simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
            next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, wireRead, usedRead, idRead, phaseRead, countLT]
            refine fetchedAt ⟨10, by decide⟩ (s := (q10 : State)) (t := q11) e.code e.running ?_ (returnDist 40 (by decide)) ?_ ?_ ?_
            next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]
            next =>
              simp only [data_profile]
              simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
            next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, wireRead, usedRead, idRead, phaseRead, countLT, slotArithmetic]
            refine fetchedAt ⟨11, by decide⟩ (s := (q11 : State)) (t := q12) e.code e.running ?_ (returnDist 44 (by decide)) ?_ ?_ ?_
            next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]
            next =>
              simp only [data_profile]
              simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
            next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, wireRead, usedRead, idRead, phaseRead, countLT, slot, Quic.PersistentCongestion.ARM64.add_result] <;> rfl
            refine fetchedAt ⟨12, by decide⟩ (s := (q12 : State)) (t := q13) e.code e.running ?_ (returnDist 48 (by decide)) ?_ ?_ ?_
            next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]
            next =>
              simp only [data_profile]
              simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
            next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, wireRead, usedRead, idRead, phaseRead, countLT, used, wireSlot, phase]
            refine fetchedAt ⟨13, by decide⟩ (s := (q13 : State)) (t := q14) e.code e.running ?_ (returnDist 52 (by decide)) ?_ ?_ ?_
            next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]
            next =>
              simp only [data_profile]
              simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
            next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, usedExtended, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, wireRead, usedRead, idRead, phaseRead, countLT]
            refine fetchedAt ⟨14, by decide⟩ (s := (q14 : State)) (t := q15) e.code e.running ?_ (returnDist 56 (by decide)) ?_ ?_ ?_
            next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]
            next =>
              simp only [data_profile]
              simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
            next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, wireRead, usedRead, idRead, phaseRead, countLT, used, wireSlot, phase]
            refine fetchedAt ⟨15, by decide⟩ (s := (q15 : State)) (t := q16) e.code e.running ?_ (returnDist 60 (by decide)) ?_ ?_ ?_
            next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]
            next =>
              simp only [data_profile]
              simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
            next =>
              change (program b).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 4) .LSL 0) _ = _
              rw [compare_inst]
              simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, wireRead, usedRead, idRead, phaseRead, countLT]
            refine fetchedAt ⟨16, by decide⟩ (s := (q16 : State)) (t := miss) e.code e.running ?_ (returnDist 64 (by decide)) ?_ ?_ ?_
            next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, miss, store, clear, ret, final, outWord]
            next =>
              simp only [data_profile]
              simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, miss, store, clear, ret, final, outWord, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
            next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, miss, store, clear, ret, final, outWord, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, wireRead, usedRead, idRead, phaseRead, countLT]
            refine fetchedAt ⟨21, by decide⟩ (s := (miss : State)) (t := store) e.code e.running ?_ (returnDist 84 (by decide)) ?_ ?_ ?_
            next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, miss, store, clear, ret, final, outWord]
            next =>
              simp only [data_profile]
              simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, miss, store, clear, ret, final, outWord, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
            next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, miss, store, clear, ret, final, outWord, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, wireRead, usedRead, idRead, phaseRead, countLT]
            refine fetchedAt ⟨22, by decide⟩ (s := (store : State)) (t := clear) e.code e.running ?_ (returnDist 88 (by decide)) ?_ ?_ ?_
            next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, miss, store, clear, ret, final, outWord]
            next =>
              simp only [data_profile]
              simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, miss, store, clear, ret, final, outWord, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
            next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, miss, store, clear, ret, final, outWord, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, wireRead, usedRead, idRead, phaseRead, countLT, len, cid, node, out, nWord, cidWord, ctWord, tblWord]
            refine fetchedAt ⟨23, by decide⟩ (s := (clear : State)) (t := ret) newImage e.running ?_ (returnDist 92 (by decide)) ?_ ?_ ?_
            next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, miss, store, clear, ret, final, outWord]
            next =>
              simp only [data_profile]
              simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, miss, store, clear, ret, final, outWord, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
            next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, miss, store, clear, ret, final, outWord, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, wireRead, usedRead, idRead, phaseRead, countLT]
            refine fetchedAt ⟨24, by decide⟩ (s := (ret : State)) (t := final) newImage e.running ?_ (returnDist 96 (by decide)) ?_ ?_ ?_
            next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, miss, store, clear, ret, final, outWord]
            next =>
              simp only [data_profile]
              simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, miss, store, clear, ret, final, outWord, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hu, hm, hcid, hindex, hoffset, hslot, idDecision, doneState, countLT]
            next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, miss, store, clear, ret, final, outWord, nRead, tblRead', ctRead', canWrite, hn, hi, hu, hm, wireRead, usedRead, idRead, phaseRead, countLT]
            exact .done _ rfl
          · simp only [Machine.Output, registered]
            rw [answered]
            refine ⟨rfl, ?_, ?_⟩
            · intro addr apart
              change (s.mem.write64 (out s) outWord).read8 addr = s.mem.read8 addr
              simp only [Memory.read8, stableCell s.mem (out s) addr outWord apart]
            · intro i hi
              exact congrArg some (wordByte s.mem (out s) outWord i hi)
          · refine ⟨rfl, rfl, e.running, ?_, rfl⟩
            intro i not0 not4 not5 not6 not7
            change i ≠ 0#5 at not0
            change i ≠ 4#5 at not4
            change i ≠ 5#5 at not5
            change i ≠ 6#5 at not6
            change i ≠ 7#5 at not7
            simp [g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, miss, store, clear, ret, final, not0, not4, not5, not6, not7, Ne.symm not0, Ne.symm not4, Ne.symm not5, Ne.symm not6, Ne.symm not7]
    · obtain ⟨hcid, hindex, hoffset⟩ := normalized hn
      have wireRead : s.mem.canRead (s.regs.regs 0#5) 8 = true := e.cidReadable (show (input s).length = 8 from hn)
      have countGE : ct.toNat ≤ idxVal.toNat := by omega
      let miss := q7.setPC (b + 84)
      let store := (miss.writeReg64 (g 5) 0).advancePC
      let outWord : Word := 0
      let clear := (store.setMem (s.mem.write64 (out s) outWord)).advancePC
      let ret := (clear.writeReg64 (g 0) 0).advancePC
      let final := ret.setPC target
      have answered : (input s).answer = outWord := by
        rw [answer_eq]
        simp [outWord, pathLength, pathCount, hn, hi, hcid, hindex, hoffset, countGE]
      have schedule : reached os.profile (key load s) = [(0,4), (4,4), (8,4), (12,4), (16,4), (20,4), (24,4), (28,4), (84,4), (88,4), (92,4), (96,4)] := by
        rw [reached_profile]
        simp [reached, sites, missAt, path, key, publicView, pathLength, pathCount, hn, hi, hcid, hindex, hoffset, countGE]
      have newImage := stableImage outWord e.code separate
      refine ⟨final, ?_, ?_, ?_, rfl⟩
      · change Fetched (program b) target s (trace os.profile (key load s)) final
        simp only [trace, schedule, List.map_cons, List.map_nil]
        refine fetchedAt ⟨0, by decide⟩ (s := (q0 : State)) (t := q1) e.code e.running ?_ (returnDist 0 (by decide)) ?_ ?_ ?_
        next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8]
        next =>
          simp only [data_profile]
          simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hcid, hindex, hoffset, countGE]
        next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, nRead, tblRead', ctRead', canWrite, hn, hi, wireRead, countGE, len, cid, node, out, nWord, cidWord, ctWord, tblWord]
        refine fetchedAt ⟨1, by decide⟩ (s := (q1 : State)) (t := q2) e.code e.running ?_ (returnDist 4 (by decide)) ?_ ?_ ?_
        next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8]
        next =>
          simp only [data_profile]
          simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hcid, hindex, hoffset, countGE]
        next =>
          change (program b).evalInst (.addSubImm .W64 .SUBS .xzr (g 4) 8 false) _ = _
          rw [compare_imm]
          simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, nRead, tblRead', ctRead', canWrite, hn, hi, wireRead, countGE]
        refine fetchedAt ⟨2, by decide⟩ (s := (q2 : State)) (t := q3) e.code e.running ?_ (returnDist 8 (by decide)) ?_ ?_ ?_
        next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8]
        next =>
          simp only [data_profile]
          simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hcid, hindex, hoffset, countGE]
        next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, nRead, tblRead', ctRead', canWrite, hn, hi, wireRead, countGE]
        refine fetchedAt ⟨3, by decide⟩ (s := (q3 : State)) (t := q4) e.code e.running ?_ (returnDist 12 (by decide)) ?_ ?_ ?_
        next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8]
        next =>
          simp only [data_profile]
          simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hcid, hindex, hoffset, countGE]
        next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, nRead, tblRead', ctRead', canWrite, hn, hi, wireRead, countGE, len, cid, node, out, nWord, cidWord, ctWord, tblWord]
        refine fetchedAt ⟨4, by decide⟩ (s := (q4 : State)) (t := q5) e.code e.running ?_ (returnDist 16 (by decide)) ?_ ?_ ?_
        next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8]
        next =>
          simp only [data_profile]
          simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hcid, hindex, hoffset, countGE]
        next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, nRead, tblRead', ctRead', canWrite, hn, hi, wireRead, countGE, idxVal]
        refine fetchedAt ⟨5, by decide⟩ (s := (q5 : State)) (t := q6) e.code e.running ?_ (returnDist 20 (by decide)) ?_ ?_ ?_
        next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8]
        next =>
          simp only [data_profile]
          simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hcid, hindex, hoffset, countGE]
        next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, nRead, tblRead', ctRead', canWrite, hn, hi, wireRead, countGE, len, cid, node, out, nWord, cidWord, ctWord, tblWord]
        refine fetchedAt ⟨6, by decide⟩ (s := (q6 : State)) (t := q7) e.code e.running ?_ (returnDist 24 (by decide)) ?_ ?_ ?_
        next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8]
        next =>
          simp only [data_profile]
          simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hcid, hindex, hoffset, countGE]
        next =>
          change (program b).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 6) .LSL 0) _ = _
          rw [compare_inst]
          simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, nRead, tblRead', ctRead', canWrite, hn, hi, wireRead, countGE]
        refine fetchedAt ⟨7, by decide⟩ (s := (q7 : State)) (t := miss) e.code e.running ?_ (returnDist 28 (by decide)) ?_ ?_ ?_
        next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, miss, store, clear, ret, final, outWord]
        next =>
          simp only [data_profile]
          simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, miss, store, clear, ret, final, outWord, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hcid, hindex, hoffset, countGE]
        next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, miss, store, clear, ret, final, outWord, nRead, tblRead', ctRead', canWrite, hn, hi, wireRead, countGE]
        refine fetchedAt ⟨21, by decide⟩ (s := (miss : State)) (t := store) e.code e.running ?_ (returnDist 84 (by decide)) ?_ ?_ ?_
        next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, miss, store, clear, ret, final, outWord]
        next =>
          simp only [data_profile]
          simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, miss, store, clear, ret, final, outWord, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hcid, hindex, hoffset, countGE]
        next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, miss, store, clear, ret, final, outWord, nRead, tblRead', ctRead', canWrite, hn, hi, wireRead, countGE]
        refine fetchedAt ⟨22, by decide⟩ (s := (store : State)) (t := clear) e.code e.running ?_ (returnDist 88 (by decide)) ?_ ?_ ?_
        next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, miss, store, clear, ret, final, outWord]
        next =>
          simp only [data_profile]
          simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, miss, store, clear, ret, final, outWord, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hcid, hindex, hoffset, countGE]
        next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, miss, store, clear, ret, final, outWord, nRead, tblRead', ctRead', canWrite, hn, hi, wireRead, countGE, len, cid, node, out, nWord, cidWord, ctWord, tblWord]
        refine fetchedAt ⟨23, by decide⟩ (s := (clear : State)) (t := ret) newImage e.running ?_ (returnDist 92 (by decide)) ?_ ?_ ?_
        next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, miss, store, clear, ret, final, outWord]
        next =>
          simp only [data_profile]
          simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, miss, store, clear, ret, final, outWord, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hcid, hindex, hoffset, countGE]
        next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, miss, store, clear, ret, final, outWord, nRead, tblRead', ctRead', canWrite, hn, hi, wireRead, countGE]
        refine fetchedAt ⟨24, by decide⟩ (s := (ret : State)) (t := final) newImage e.running ?_ (returnDist 96 (by decide)) ?_ ?_ ?_
        next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, miss, store, clear, ret, final, outWord]
        next =>
          simp only [data_profile]
          simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, miss, store, clear, ret, final, outWord, cid, len, node, out, slot, pathLength, pathCount, hn, hi, hcid, hindex, hoffset, countGE]
        next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, miss, store, clear, ret, final, outWord, nRead, tblRead', ctRead', canWrite, hn, hi, wireRead, countGE]
        exact .done _ rfl
      · simp only [Machine.Output, registered]
        rw [answered]
        refine ⟨rfl, ?_, ?_⟩
        · intro addr apart
          change (s.mem.write64 (out s) outWord).read8 addr = s.mem.read8 addr
          simp only [Memory.read8, stableCell s.mem (out s) addr outWord apart]
        · intro i hi
          exact congrArg some (wordByte s.mem (out s) outWord i hi)
      · refine ⟨rfl, rfl, e.running, ?_, rfl⟩
        intro i not0 not4 not5 not6 not7
        change i ≠ 0#5 at not0
        change i ≠ 4#5 at not4
        change i ≠ 5#5 at not5
        change i ≠ 6#5 at not6
        change i ≠ 7#5 at not7
        simp [g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, q4, q5, q6, q7, q8, miss, store, clear, ret, final, not0, not4, not5, not6, not7, Ne.symm not0, Ne.symm not4, Ne.symm not5, Ne.symm not6, Ne.symm not7]
  · let miss := q2.setPC (b + 84)
    let store := (miss.writeReg64 (g 5) 0).advancePC
    let outWord : Word := 0
    let clear := (store.setMem (s.mem.write64 (out s) outWord)).advancePC
    let ret := (clear.writeReg64 (g 0) 0).advancePC
    let final := ret.setPC target
    have answered : (input s).answer = outWord := by
      rw [answer_eq]
      simp [outWord, pathLength, pathCount, hn]
    have schedule : reached os.profile (key load s) = [(0,4), (4,4), (8,4), (84,4), (88,4), (92,4), (96,4)] := by
      rw [reached_profile]
      simp [reached, sites, missAt, path, key, publicView, pathLength, pathCount, hn]
    have newImage := stableImage outWord e.code separate
    refine ⟨final, ?_, ?_, ?_, rfl⟩
    · change Fetched (program b) target s (trace os.profile (key load s)) final
      simp only [trace, schedule, List.map_cons, List.map_nil]
      refine fetchedAt ⟨0, by decide⟩ (s := (q0 : State)) (t := q1) e.code e.running ?_ (returnDist 0 (by decide)) ?_ ?_ ?_
      next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3]
      next =>
        simp only [data_profile]
        simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, cid, len, node, out, slot, pathLength, pathCount, hn]
      next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, nRead, tblRead', ctRead', canWrite, hn, len, cid, node, out, nWord, cidWord, ctWord, tblWord]
      refine fetchedAt ⟨1, by decide⟩ (s := (q1 : State)) (t := q2) e.code e.running ?_ (returnDist 4 (by decide)) ?_ ?_ ?_
      next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3]
      next =>
        simp only [data_profile]
        simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, cid, len, node, out, slot, pathLength, pathCount, hn]
      next =>
        change (program b).evalInst (.addSubImm .W64 .SUBS .xzr (g 4) 8 false) _ = _
        rw [compare_imm]
        simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, nRead, tblRead', ctRead', canWrite, hn]
      refine fetchedAt ⟨2, by decide⟩ (s := (q2 : State)) (t := miss) e.code e.running ?_ (returnDist 8 (by decide)) ?_ ?_ ?_
      next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, miss, store, clear, ret, final, outWord]
      next =>
        simp only [data_profile]
        simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, miss, store, clear, ret, final, outWord, cid, len, node, out, slot, pathLength, pathCount, hn]
      next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, miss, store, clear, ret, final, outWord, nRead, tblRead', ctRead', canWrite, hn]
      refine fetchedAt ⟨21, by decide⟩ (s := (miss : State)) (t := store) e.code e.running ?_ (returnDist 84 (by decide)) ?_ ?_ ?_
      next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, miss, store, clear, ret, final, outWord]
      next =>
        simp only [data_profile]
        simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, miss, store, clear, ret, final, outWord, cid, len, node, out, slot, pathLength, pathCount, hn]
      next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, miss, store, clear, ret, final, outWord, nRead, tblRead', ctRead', canWrite, hn]
      refine fetchedAt ⟨22, by decide⟩ (s := (store : State)) (t := clear) e.code e.running ?_ (returnDist 88 (by decide)) ?_ ?_ ?_
      next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, miss, store, clear, ret, final, outWord]
      next =>
        simp only [data_profile]
        simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, miss, store, clear, ret, final, outWord, cid, len, node, out, slot, pathLength, pathCount, hn]
      next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, miss, store, clear, ret, final, outWord, nRead, tblRead', ctRead', canWrite, hn, len, cid, node, out, nWord, cidWord, ctWord, tblWord]
      refine fetchedAt ⟨23, by decide⟩ (s := (clear : State)) (t := ret) newImage e.running ?_ (returnDist 92 (by decide)) ?_ ?_ ?_
      next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, miss, store, clear, ret, final, outWord]
      next =>
        simp only [data_profile]
        simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, miss, store, clear, ret, final, outWord, cid, len, node, out, slot, pathLength, pathCount, hn]
      next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, miss, store, clear, ret, final, outWord, nRead, tblRead', ctRead', canWrite, hn]
      refine fetchedAt ⟨24, by decide⟩ (s := (ret : State)) (t := final) newImage e.running ?_ (returnDist 96 (by decide)) ?_ ?_ ?_
      next => simp [e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, miss, store, clear, ret, final, outWord]
      next =>
        simp only [data_profile]
        simp [key, publicView, observe, instructions, data, e.pc, b, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, miss, store, clear, ret, final, outWord, cid, len, node, out, slot, pathLength, pathCount, hn]
      next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, compare_carry, flagsEq, flagsCarry, andIndex, e.pc, link, b, target, g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, miss, store, clear, ret, final, outWord, nRead, tblRead', ctRead', canWrite, hn]
      exact .done _ rfl
    · simp only [Machine.Output, registered]
      rw [answered]
      refine ⟨rfl, ?_, ?_⟩
      · intro addr apart
        change (s.mem.write64 (out s) outWord).read8 addr = s.mem.read8 addr
        simp only [Memory.read8, stableCell s.mem (out s) addr outWord apart]
      · intro i hi
        exact congrArg some (wordByte s.mem (out s) outWord i hi)
    · refine ⟨rfl, rfl, e.running, ?_, rfl⟩
      intro i not0 not4 not5 not6 not7
      change i ≠ 0#5 at not0
      change i ≠ 4#5 at not4
      change i ≠ 5#5 at not5
      change i ≠ 6#5 at not6
      change i ≠ 7#5 at not7
      simp [g, q0, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q0, q1, q2, q3, miss, store, clear, ret, final, not0, not4, not5, not6, not7, Ne.symm not0, Ne.symm not4, Ne.symm not5, Ne.symm not6, Ne.symm not7]

private theorem baseline (os : OS) : Equal (registered os).Requirements := by
  apply equal_from_fetched
  · exact replay os
  · intro load s left right a b ha hb
    exact unique ha hb
  · intro load s e
    apply footprint_from_layout _ _ e.layout
    exact offset_from_table _ e.tablePosition

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

#print axioms linux_equal
#print axioms windows_equal
#print axioms macos_equal

end Quic.ConnFind.ARM64
