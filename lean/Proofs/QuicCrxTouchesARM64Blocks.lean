import Proofs.QuicCrxTouchesARM64Decode

namespace Quic.CrxTouches.ARM64
open Arm64

abbrev run (base : Word) (i : Nat) (s : State) : State :=
  (program base).evalInst instructions[i]! s

def putReg (s : State) (r : BitVec 5) (v : Word) : State :=
  s.writeReg64 (.gpr r) v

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

theorem loadCount (base : Word) (s : State)
    (allow : s.mem.canRead (reg s 0) 8 = true) :
    run base 0 s = (putReg (putReg s 0 (reg s 0 + 8)) 3 (s.mem.read64 (reg s 0))).advancePC := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, execLdr,
    evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized,
    show s.mem.canRead (s.readReg64 (.gpr 0#5)) 8 = true from allow, State.writeReg]

theorem loadQuery (base : Word) (s : State)
    (low : s.mem.canRead (reg s 1) 8 = true) (high : s.mem.canRead (reg s 1 + 8) 8 = true) :
    run base 1 s = (putReg (putReg s 4 (s.mem.read64 (reg s 1))) 5
      (s.mem.read64 (reg s 1 + 8))).advancePC := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, execLdp,
    evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, State.writeReg,
    show s.mem.canRead (s.readReg64 (.gpr 1#5)) 8 = true from low,
    show s.mem.canRead (s.readReg64 (.gpr 1#5) + 8#64) 8 = true from high]

theorem initResult (base : Word) (s : State) :
    run base 2 s = (putReg s 1 0).advancePC := rfl

theorem branchEmpty (base : Word) (s : State) :
    run base 3 s = if reg s 3 = 0 then s.setPC (s.pc + 32) else s.advancePC := by
  simp [run, instructions, Program.evalInst, execInstWithSvc, State.readReg, reg]

theorem loadPair (base : Word) (s : State)
    (low : s.mem.canRead (reg s 0) 8 = true) (high : s.mem.canRead (reg s 0 + 8) 8 = true) :
    run base 4 s = (putReg (putReg (putReg s 0 (reg s 0 + 16)) 6
      (s.mem.read64 (reg s 0))) 7 (s.mem.read64 (reg s 0 + 8))).advancePC := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, execLdp,
    evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, State.writeReg,
    show s.mem.canRead (s.readReg64 (.gpr 0#5)) 8 = true from low,
    show s.mem.canRead (s.readReg64 (.gpr 0#5) + 8#64) 8 = true from high]

theorem decrement (base : Word) (s : State) :
    run base 5 s = (putReg s 3 (reg s 3 - 1)).advancePC := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub,
    State.readReg, State.writeReg]
  rw [show 18446744073709551614#64 = ~~~1#64 from rfl, subtractCarry]

theorem compareFirst (base : Word) (s : State) :
    run base 6 s = (s.setPState (compareFlags (reg s 5) (reg s 6))).advancePC := by
  simp [run, instructions, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, compareFlags, State.writeReg64, reg]

theorem branchAfter (base : Word) (s : State) (a b : Word) (flags : s.pstate = compareFlags a b) :
    run base 7 s = if a.toNat < b.toNat then s.setPC (s.pc - 16) else s.advancePC := by
  simp [run, instructions, Program.evalInst, execInstWithSvc, ConditionHolds, flags, compareCarry,
    Nat.not_le, BitVec.sub_eq_add_neg]

theorem compareSecond (base : Word) (s : State) :
    run base 8 s = (s.setPState (compareFlags (reg s 4) (reg s 7))).advancePC := by
  simp [run, instructions, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, compareFlags, State.writeReg64, reg]

theorem branchBefore (base : Word) (s : State) (a b : Word) (flags : s.pstate = compareFlags a b) :
    run base 9 s = if b.toNat < a.toNat then s.setPC (s.pc - 24) else s.advancePC := by
  have same : a = b ↔ a.toNat = b.toNat :=
    ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  simp [run, instructions, Program.evalInst, execInstWithSvc, ConditionHolds, flags, compareCarry,
    compareZero, same, show b.toNat ≤ a.toNat ∧ a.toNat ≠ b.toNat ↔ b.toNat < a.toNat by omega,
    BitVec.sub_eq_add_neg]

theorem markTouch (base : Word) (s : State) :
    run base 10 s = (putReg s 1 1).advancePC := rfl

theorem storeResult (base : Word) (s : State)
    (allow : s.mem.canWrite (reg s 2) 8 = true) :
    run base 11 s = (s.setMem (s.mem.write64 (reg s 2) (reg s 1))).advancePC := by
  simp [run, instructions, Program.evalInst, execInstWithSvc, execStr, evalAddrMode,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.writeSized,
    show s.mem.canWrite (s.readReg64 (.gpr 2#5)) 8 = true from allow, reg]

theorem statusZero (base : Word) (s : State) :
    run base 12 s = (putReg s 0 0).advancePC := rfl

theorem returnToCaller (base : Word) (s : State) :
    run base 13 s = s.setPC (reg s 30) := rfl

end Quic.CrxTouches.ARM64
