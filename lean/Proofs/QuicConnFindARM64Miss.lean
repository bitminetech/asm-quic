import Proofs.QuicConnFindARM64Fetch
import Proofs.QuicConnFindReference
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

theorem replay_wrong_length (os : OS) (load : Load os.profile) (s : State) (e : Entry os load s) (wrongLength : s.mem.read64 (len s) ≠ 8#64) :
    ∃ t, (registered os).fetched load s (trace os.profile (key load s)) t ∧
      (registered os).Output s t ∧ (registered os).returned load s t ∧
      (registered os).status t = some 0 := by
  let b := load.actualEntry
  let target := load.actualCall + 4
  have link : s.regs.regs 30#5 = load.actualCall + 4#64 := e.link
  let nVal := s.mem.read64 (len s)
  have nRead : s.mem.canRead (s.regs.regs 1#5) 8 = true := e.lengthReadable
  have canWrite : s.mem.canWrite (s.regs.regs 3#5) 8 = true := e.outputWritable
  have nWord : s.mem.read64 (s.regs.regs 1#5) = nVal := rfl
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
  let q1 := (s.writeReg64 (g 4) nVal).advancePC
  let q2 := (q1.setPState (cmpFlags nVal 8)).advancePC
  have returnDist (i : Nat) (hi : i < 100) : b + BitVec.ofNat 64 i ≠ target :=
    (e.returnSeparate i hi).symm
  have hn : nVal ≠ 8#64 := wrongLength
  let miss := q2.setPC (b + 84)
  let store := (miss.writeReg64 (g 5) 0).advancePC
  let outWord : Word := 0
  let clear := (store.setMem (s.mem.write64 (out s) outWord)).advancePC
  let ret := (clear.writeReg64 (g 0) 0).advancePC
  let final := ret.setPC target
  have answered : (input s).answer = outWord := by
    rw [answer_eq]
    simp [outWord, pathLength, hn]
  have schedule : reached os.profile (key load s) = [(0,4), (4,4), (8,4), (84,4), (88,4), (92,4), (96,4)] := by
    cases os <;> simp [reached, sites, missAt, path, key, publicView, OS.profile, pathLength, hn]
  have newImage := stableImage outWord e.code separate
  refine ⟨final, ?_, ?_, ?_, rfl⟩
  · change Fetched (program b) target s (trace os.profile (key load s)) final
    simp only [trace, schedule, List.map_cons, List.map_nil]
    refine fetchedAt ⟨0, by decide⟩ (s := s) (t := q1) e.code e.running ?_ (returnDist 0 (by decide)) ?_ ?_ ?_
    next => simp [e.pc, b, g, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q1, q2]
    next => cases os <;> simp [OS.profile, key, publicView, observe, instructions, data, e.pc, b, g, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q1, q2, cid, len, node, out, pathLength, hn]
    next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, flagsEq, e.pc, link, b, target, g, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q1, q2, nRead, canWrite, hn, len, cid, node, out, nWord]
    refine fetchedAt ⟨1, by decide⟩ (s := (q1 : State)) (t := q2) e.code e.running ?_ (returnDist 4 (by decide)) ?_ ?_ ?_
    next => simp [e.pc, b, g, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q1, q2]
    next => cases os <;> simp [OS.profile, key, publicView, observe, instructions, data, e.pc, b, g, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q1, q2, cid, len, node, out, pathLength, hn]
    next =>
      change (program b).evalInst (.addSubImm .W64 .SUBS .xzr (g 4) 8 false) _ = _
      rw [compare_imm]
      simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, flagsEq, e.pc, link, b, target, g, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q1, q2, nRead, canWrite, hn]
    refine fetchedAt ⟨2, by decide⟩ (s := (q2 : State)) (t := miss) e.code e.running ?_ (returnDist 8 (by decide)) ?_ ?_ ?_
    next => simp [e.pc, b, g, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q1, q2, miss, store, clear, ret, final, outWord]
    next => cases os <;> simp [OS.profile, key, publicView, observe, instructions, data, e.pc, b, g, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q1, q2, miss, store, clear, ret, final, outWord, cid, len, node, out, pathLength, hn]
    next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, flagsEq, e.pc, link, b, target, g, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q1, q2, miss, store, clear, ret, final, outWord, nRead, canWrite, hn]
    refine fetchedAt ⟨21, by decide⟩ (s := (miss : State)) (t := store) e.code e.running ?_ (returnDist 84 (by decide)) ?_ ?_ ?_
    next => simp [e.pc, b, g, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q1, q2, miss, store, clear, ret, final, outWord]
    next => cases os <;> simp [OS.profile, key, publicView, observe, instructions, data, e.pc, b, g, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q1, q2, miss, store, clear, ret, final, outWord, cid, len, node, out, pathLength, hn]
    next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, flagsEq, e.pc, link, b, target, g, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q1, q2, miss, store, clear, ret, final, outWord, nRead, canWrite, hn]
    refine fetchedAt ⟨22, by decide⟩ (s := (store : State)) (t := clear) e.code e.running ?_ (returnDist 88 (by decide)) ?_ ?_ ?_
    next => simp [e.pc, b, g, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q1, q2, miss, store, clear, ret, final, outWord]
    next => cases os <;> simp [OS.profile, key, publicView, observe, instructions, data, e.pc, b, g, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q1, q2, miss, store, clear, ret, final, outWord, cid, len, node, out, pathLength, hn]
    next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, flagsEq, e.pc, link, b, target, g, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q1, q2, miss, store, clear, ret, final, outWord, nRead, canWrite, hn, len, cid, node, out, nWord]
    refine fetchedAt ⟨23, by decide⟩ (s := (clear : State)) (t := ret) newImage e.running ?_ (returnDist 92 (by decide)) ?_ ?_ ?_
    next => simp [e.pc, b, g, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q1, q2, miss, store, clear, ret, final, outWord]
    next => cases os <;> simp [OS.profile, key, publicView, observe, instructions, data, e.pc, b, g, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q1, q2, miss, store, clear, ret, final, outWord, cid, len, node, out, pathLength, hn]
    next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, flagsEq, e.pc, link, b, target, g, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q1, q2, miss, store, clear, ret, final, outWord, nRead, canWrite, hn]
    refine fetchedAt ⟨24, by decide⟩ (s := (ret : State)) (t := final) newImage e.running ?_ (returnDist 96 (by decide)) ?_ ?_ ?_
    next => simp [e.pc, b, g, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q1, q2, miss, store, clear, ret, final, outWord]
    next => cases os <;> simp [OS.profile, key, publicView, observe, instructions, data, e.pc, b, g, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q1, q2, miss, store, clear, ret, final, outWord, cid, len, node, out, pathLength, hn]
    next => simp [instructions, Program.evalInst, execInstWithSvc, execLdr, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, MemWidth.bytes, execAddSubImm, execAddSubShift, evalAddSub, execLogicalImm, evalLogical, shiftVal, shift64, execMoveWide, ConditionHolds, compareZero, flagsEq, e.pc, link, b, target, g, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q1, q2, miss, store, clear, ret, final, outWord, nRead, canWrite, hn]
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
    simp [g, State.setMem, State.setPState, State.advancePC, State.setPC, State.readReg, State.readReg64, State.readReg32, State.writeReg64, State.writeReg32, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc, q1, q2, miss, store, clear, ret, final, not0, not4, not5, not6, not7, Ne.symm not0, Ne.symm not4, Ne.symm not5, Ne.symm not6, Ne.symm not7]


end Quic.ConnFind.ARM64
