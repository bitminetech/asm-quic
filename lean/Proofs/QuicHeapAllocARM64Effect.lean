import Proofs.QuicHeapAllocARM64Fetch

namespace Quic.HeapAlloc.ARM64
open Arm64 Registered

abbrev putReg (s : State) (r : BitVec 5) (v : Word) : State :=
  s.writeReg64 (.gpr r) v

abbrev run (base : Word) (i : Nat) (s : State) : State :=
  (program base).evalInst instructions[i]! s

def compareFlags (a b : Word) : PState := (AddWithCarry64 a (~~~b) true).2

theorem compareCarry (a b : Word) : (compareFlags a b).c = decide (b.toNat ≤ a.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem subtractCarry (a b : Word) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  calc
    1#64 + (~~~b + a) = (1#64 + ~~~b) + a := (BitVec.add_assoc _ _ _).symm
    _ = a + (1#64 + ~~~b) := BitVec.add_comm _ _
    _ = a + (~~~b + 1#64) := congrArg (fun w => a + w) (BitVec.add_comm _ _)

theorem compareZero (a b : Word) : (compareFlags a b).z = decide (a = b) := by
  have h : (compareFlags a b).z = ((AddWithCarry64 a (~~~b) true).1 == 0) := rfl
  rw [h, subtractCarry]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro hz
    have summed := congrArg (fun w : Word => w + b) hz
    have zero : -b + b = 0 := by rw [BitVec.add_comm, ← BitVec.sub_eq_add_neg]; simp
    simpa [BitVec.sub_eq_add_neg, BitVec.add_assoc, zero] using summed
  · rintro rfl
    simp


theorem addCarry (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65), Nat.add_comm]

def branchOn (s : State) (c : CondCode) (delta : Word) : State :=
  if ConditionHolds c s.pstate then s.setPC (s.pc + delta) else s.advancePC

theorem branchHI (s : State) (left right delta : Word) (flags : s.pstate = compareFlags left right) :
    branchOn s .HI delta = if right.toNat < left.toNat then s.setPC (s.pc + delta) else s.advancePC := by
  have same : left = right ↔ left.toNat = right.toNat :=
    ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  simp [branchOn, ConditionHolds, flags, compareCarry, compareZero, same,
    show right.toNat ≤ left.toNat ∧ left.toNat ≠ right.toNat ↔ right.toNat < left.toNat by omega]

theorem branchCS (s : State) (left right delta : Word) (flags : s.pstate = compareFlags left right) :
    branchOn s .CS delta = if right.toNat ≤ left.toNat then s.setPC (s.pc + delta) else s.advancePC := by
  simp [branchOn, ConditionHolds, flags, compareCarry]

theorem branchEQ (s : State) (left right delta : Word) (flags : s.pstate = compareFlags left right) :
    branchOn s .EQ delta = if left = right then s.setPC (s.pc + delta) else s.advancePC := by
  simp [branchOn, ConditionHolds, flags, compareZero]

theorem branchNE (s : State) (left right delta : Word) (flags : s.pstate = compareFlags left right) :
    branchOn s .NE delta = if left ≠ right then s.setPC (s.pc + delta) else s.advancePC := by
  simp [branchOn, ConditionHolds, flags, compareZero]

set_option linter.unusedSimpArgs false

theorem effect0 (base : Word) (s : State)
    (allow : s.mem.canRead ((reg s 0) + 952) 8 = true) : run base 0 s = (putReg s 8 (s.mem.read64 ((reg s 0) + 952))).advancePC := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect1 (base : Word) (s : State)
    (allow : s.mem.canRead ((reg s 1)) 8 = true) : run base 1 s = (putReg s 1 (s.mem.read64 ((reg s 1)))).advancePC := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect2 (base : Word) (s : State) : run base 2 s = (putReg s 9 ((reg s 8) - 16)).advancePC := by
  have carry (v : Word) : (AddWithCarry64 v (18446744073709551599#64) true).1 = v - 16 := subtractCarry v 16
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry, carry]

theorem effect3 (base : Word) (s : State) : run base 3 s = (s.setPState (compareFlags (reg s 1) (reg s 9))).advancePC := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry, State.writeReg64]

theorem effect4 (base : Word) (s : State) : run base 4 s = branchOn s .HI (200) := by
  rfl

theorem effect5 (base : Word) (s : State) : run base 5 s = (putReg s 1 ((reg s 1) + 16)).advancePC := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry]

theorem effect6 (base : Word) (s : State) : run base 6 s = (putReg s 9 6).advancePC := by
  rfl

theorem effect7 (base : Word) (s : State) : run base 7 s = (putReg s 10 64).advancePC := by
  rfl

theorem effect8 (base : Word) (s : State) : run base 8 s = (s.setPState (compareFlags (reg s 10) (reg s 1))).advancePC := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry, State.writeReg64]

theorem effect9 (base : Word) (s : State) : run base 9 s = branchOn s .CS (16) := by
  rfl

theorem effect10 (base : Word) (s : State) : run base 10 s = (putReg s 10 ((reg s 10) + (reg s 10))).advancePC := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry]

theorem effect11 (base : Word) (s : State) : run base 11 s = (putReg s 9 ((reg s 9) + 1)).advancePC := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry]

theorem effect12 (base : Word) (s : State) : run base 12 s = s.setPC (s.pc + (-16)) := by
  rfl

theorem effect13 (base : Word) (s : State) : run base 13 s = (putReg s 11 (reg s 9)).advancePC := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalLogical, shiftVal, shift64, State.readReg, State.readReg64, State.writeReg]

theorem effect14 (base : Word) (s : State) : run base 14 s = (putReg s 12 ((reg s 0) + 968)).advancePC := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry]

theorem effect15 (base : Word) (s : State) : run base 15 s = (putReg s 13 (-1)).advancePC := by
  rfl

theorem effect16 (base : Word) (s : State)
    (allow : s.mem.canRead ((reg s 12) + ((reg s 9) <<< 3)) 8 = true) : run base 16 s = (putReg s 14 (s.mem.read64 ((reg s 12) + ((reg s 9) <<< 3)))).advancePC := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect17 (base : Word) (s : State) : run base 17 s = (s.setPState (compareFlags (reg s 14) (reg s 13))).advancePC := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry, State.writeReg64]

theorem effect18 (base : Word) (s : State) : run base 18 s = branchOn s .NE (24) := by
  rfl

theorem effect19 (base : Word) (s : State) : run base 19 s = (s.setPState (compareFlags (reg s 10) (reg s 8))).advancePC := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry, State.writeReg64]

theorem effect20 (base : Word) (s : State) : run base 20 s = branchOn s .EQ (136) := by
  rfl

theorem effect21 (base : Word) (s : State) : run base 21 s = (putReg s 10 ((reg s 10) + (reg s 10))).advancePC := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry]

theorem effect22 (base : Word) (s : State) : run base 22 s = (putReg s 9 ((reg s 9) + 1)).advancePC := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry]

theorem effect23 (base : Word) (s : State) : run base 23 s = s.setPC (s.pc + (-28)) := by
  rfl

theorem effect24 (base : Word) (s : State)
    (allow : s.mem.canRead ((reg s 0) + 944) 8 = true) : run base 24 s = (putReg s 8 (s.mem.read64 ((reg s 0) + 944))).advancePC := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect25 (base : Word) (s : State) : run base 25 s = (putReg s 8 ((reg s 0) + (reg s 8))).advancePC := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry]

theorem effect26 (base : Word) (s : State) : run base 26 s = (putReg s 1 ((reg s 8) + (reg s 14))).advancePC := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry]

theorem effect27 (base : Word) (s : State)
    (allow : s.mem.canRead ((reg s 1) + 8) 8 = true) : run base 27 s = (putReg s 15 (s.mem.read64 ((reg s 1) + 8))).advancePC := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect28 (base : Word) (s : State)
    (allow : s.mem.canWrite ((reg s 12) + ((reg s 9) <<< 3)) 8 = true) : run base 28 s = (s.setMem (s.mem.write64 ((reg s 12) + ((reg s 9) <<< 3)) (reg s 15))).advancePC := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect29 (base : Word) (s : State) : run base 29 s = (s.setPState (compareFlags (reg s 15) (reg s 13))).advancePC := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry, State.writeReg64]

theorem effect30 (base : Word) (s : State) : run base 30 s = branchOn s .EQ (12) := by
  rfl

theorem effect31 (base : Word) (s : State) : run base 31 s = (putReg s 15 ((reg s 8) + (reg s 15))).advancePC := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry]

theorem effect32 (base : Word) (s : State)
    (allow : s.mem.canWrite ((reg s 15) + 16) 8 = true) : run base 32 s = (s.setMem (s.mem.write64 ((reg s 15) + 16) (reg s 13))).advancePC := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect33 (base : Word) (s : State) : run base 33 s = (s.setPState (compareFlags (reg s 9) (reg s 11))).advancePC := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry, State.writeReg64]

theorem effect34 (base : Word) (s : State) : run base 34 s = branchOn s .EQ (48) := by
  rfl

theorem effect35 (base : Word) (s : State) : run base 35 s = (putReg s 9 ((reg s 9) - 1)).advancePC := by
  have carry (v : Word) : (AddWithCarry64 v (18446744073709551614#64) true).1 = v - 1 := subtractCarry v 1
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry, carry]

theorem effect36 (base : Word) (s : State) : run base 36 s = (putReg s 10 ((reg s 10) >>> 1)).advancePC := by
  have shift (v : Word) : evalBitfield .W64 .UBFM v v 1 63 = v >>> 1 := rfl
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, shift]

theorem effect37 (base : Word) (s : State) : run base 37 s = (putReg s 15 ((reg s 14) + (reg s 10))).advancePC := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry]

theorem effect38 (base : Word) (s : State) : run base 38 s = (putReg s 16 ((reg s 8) + (reg s 15))).advancePC := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry]

theorem effect39 (base : Word) (s : State)
    (allow : s.mem.canWrite ((reg s 16)) 4 = true) : run base 39 s = (s.setMem (s.mem.write32 ((reg s 16)) ((reg s 9).setWidth 32))).advancePC := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect40 (base : Word) (s : State) : run base 40 s = (putReg s 17 1).advancePC := by
  rfl

theorem effect41 (base : Word) (s : State)
    (allow : s.mem.canWrite ((reg s 16) + 4) 4 = true) : run base 41 s = (s.setMem (s.mem.write32 ((reg s 16) + 4) ((reg s 17).setWidth 32))).advancePC := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect42 (base : Word) (s : State)
    (allow : s.mem.canWrite ((reg s 16) + 8) 8 = true) : run base 42 s = (s.setMem (s.mem.write64 ((reg s 16) + 8) (reg s 13))).advancePC := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect43 (base : Word) (s : State)
    (allow : s.mem.canWrite ((reg s 16) + 16) 8 = true) : run base 43 s = (s.setMem (s.mem.write64 ((reg s 16) + 16) (reg s 13))).advancePC := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect44 (base : Word) (s : State)
    (allow : s.mem.canWrite ((reg s 12) + ((reg s 9) <<< 3)) 8 = true) : run base 44 s = (s.setMem (s.mem.write64 ((reg s 12) + ((reg s 9) <<< 3)) (reg s 15))).advancePC := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect45 (base : Word) (s : State) : run base 45 s = s.setPC (s.pc + (-48)) := by
  rfl

theorem effect46 (base : Word) (s : State)
    (allow : s.mem.canWrite ((reg s 1)) 4 = true) : run base 46 s = (s.setMem (s.mem.write32 ((reg s 1)) ((reg s 11).setWidth 32))).advancePC := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect47 (base : Word) (s : State)
    (allow : s.mem.canWrite ((reg s 1) + 4) 4 = true) : run base 47 s = (s.setMem (s.mem.write32 ((reg s 1) + 4) 0)).advancePC := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect48 (base : Word) (s : State)
    (allow : s.mem.canRead ((reg s 0) + 960) 8 = true) : run base 48 s = (putReg s 9 (s.mem.read64 ((reg s 0) + 960))).advancePC := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect49 (base : Word) (s : State) : run base 49 s = (putReg s 9 ((reg s 9) + (reg s 10))).advancePC := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry]

theorem effect50 (base : Word) (s : State)
    (allow : s.mem.canWrite ((reg s 0) + 960) 8 = true) : run base 50 s = (s.setMem (s.mem.write64 ((reg s 0) + 960) (reg s 9))).advancePC := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect51 (base : Word) (s : State) : run base 51 s = (putReg s 1 ((reg s 1) - (reg s 0))).advancePC := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry]

theorem effect52 (base : Word) (s : State) : run base 52 s = (putReg s 1 ((reg s 1) + 16)).advancePC := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry]

theorem effect53 (base : Word) (s : State) : run base 53 s = s.setPC (s.pc + (8)) := by
  rfl

theorem effect54 (base : Word) (s : State) : run base 54 s = (putReg s 1 0).advancePC := by
  rfl

theorem effect55 (base : Word) (s : State)
    (allow : s.mem.canWrite ((reg s 2)) 8 = true) : run base 55 s = (s.setMem (s.mem.write64 ((reg s 2)) (reg s 1))).advancePC := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect56 (base : Word) (s : State) : run base 56 s = (putReg s 0 0).advancePC := by
  rfl

theorem effect57 (base : Word) (s : State) : run base 57 s = s.setPC (reg s 30) := by
  rfl

end Quic.HeapAlloc.ARM64
