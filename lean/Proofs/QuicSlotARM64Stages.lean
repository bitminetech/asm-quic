import Expected.QuicSlotARM64Stages

namespace Quic.Slot.ARM64

open Arm64

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private theorem compareZero (a b : Word) :
    (AddWithCarry64 a (~~~b) true).2.z = (a == b) := by
  have left := a.isLt
  have right := b.isLt
  apply Bool.eq_iff_iff.mpr
  simp only [AddWithCarry64, beq_iff_eq, if_true]
  simp only [← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_zero, BitVec.toNat_add,
    BitVec.toNat_ofNat, BitVec.toNat_not,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65)]
  have upper : 2 ^ 65 = 36893488147419103232 := rfl
  have lower : 2 ^ 64 = 18446744073709551616 := rfl
  rw [upper, lower] at *
  omega

private theorem addValue (a b : Word) :
    (AddWithCarry64 a b false).1 = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65), Nat.add_comm]

private theorem indexProduct (handle stride table : Word) :
    (handle.setWidth 32).setWidth 64 * stride + table = candidate table stride handle := by
  apply BitVec.eq_of_toNat_eq
  simp [candidate, slotOffset, index, BitVec.toNat_add, BitVec.toNat_mul,
    BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64),
    Nat.add_comm, Nat.mod_add_mod, Nat.add_mod_mod]

private theorem highWidth (handle : Word) :
    (generation handle).setWidth 64 = handle >>> 32 := by
  apply BitVec.eq_of_toNat_eq
  simp [generation, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
  have bound : handle.toNat >>> 32 < 4294967296 := by
    rw [Nat.shiftRight_eq_div_pow]
    change handle.toNat / 4294967296 < 4294967296
    have := handle.isLt
    omega
  rw [Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt (Nat.lt_trans bound (by decide))]

private theorem extends_eq (a b : BitVec 32) : a.setWidth 64 = b.setWidth 64 ↔ a = b := by
  simp only [← BitVec.toNat_inj, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]

private theorem extends_zero (a : BitVec 32) : a.setWidth 64 = 0#64 ↔ a = 0#32 := by
  simp only [← BitVec.toNat_inj, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
  rfl

macro "expand_slot_steps" : tactic =>
  `(tactic| simp only [eval, List.foldl_cons, List.foldl_nil, instructions,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some])

theorem computes_candidate : CandidateExpected := by
  intro p s strideRead tableRead
  dsimp only
  intro idx
  simp [State.readReg64, RegFile.read] at strideRead tableRead idx
  expand_slot_steps
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Memory.readSized, execDataProc3,
    execAddSubShift, evalAddSub, shiftVal, shift64, addValue,
    State.readReg64, State.writeReg64, State.readReg, State.writeReg,
    State.setPState, State.advancePC, State.setPC, State.setMem,
    RegFile.read, RegFile.write, strideRead, tableRead, idx, readInput, indexProduct, BitVec.add_assoc]

theorem checks_generation : GenerationExpected := by
  intro p s
  dsimp only
  intro readable
  simp [State.readReg64, RegFile.read] at readable
  expand_slot_steps
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Memory.readSized,
    execAddSubShift, evalAddSub, shiftVal, shift64, compareZero,
    State.readReg64, State.writeReg64, State.readReg, State.writeReg, State.readReg32, State.writeReg32,
    State.setPState, State.advancePC, State.setPC, State.setMem, ConditionHolds,
    RegFile.read, RegFile.write, readable, BitVec.add_assoc, ← highWidth]
  split <;> simp_all [extends_eq]

theorem checks_live : InUseExpected := by
  intro p s
  dsimp only
  intro readable
  simp [State.readReg64, RegFile.read] at readable
  expand_slot_steps
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Memory.readSized,
    State.readReg64, State.writeReg64, State.readReg, State.writeReg, State.readReg32, State.writeReg32,
    State.advancePC, State.setPC, State.setMem, RegFile.read, RegFile.write, readable,
    BitVec.add_assoc]
  split <;> simp_all [extends_zero]

theorem writes_offset : OutputExpected := by
  intro p s reject writable
  simp [State.readReg64, RegFile.read] at writable
  cases reject <;> dsimp only [Bool.false_eq_true, ↓reduceIte] <;> expand_slot_steps
  all_goals simp [Program.evalInst, execInstWithSvc, execStr, execMoveWide,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Memory.writeSized, State.readReg64, State.writeReg64,
    State.readReg, State.writeReg, State.advancePC, State.setPC, State.setMem,
    RegFile.read, RegFile.write, writable]

end Quic.Slot.ARM64
