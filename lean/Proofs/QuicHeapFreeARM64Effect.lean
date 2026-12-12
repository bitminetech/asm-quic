import Proofs.QuicHeapFreeARM64Zero

namespace Quic.HeapFree.ARM64

open Arm64 Quic.Baseline Registered
open Quic.HeapAlloc.ARM64 (putReg putReg_same putReg_other compareFlags addCarry subtractCarry branchOn)

abbrev run (base : Word) (i : Nat) (s : State) : State :=
  (program base).evalInst instructions[i]! s

set_option linter.unusedSimpArgs false

theorem effect0 (base : Word) (s : State) (allow : s.mem.canRead (reg s 1) 8 = true) :
    run base 0 s = ((putReg s 1 (s.mem.read64 (reg s 1))).advancePC) := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect1 (base : Word) (s : State) :
    run base 1 s = (if reg s 1 == 0 then s.setPC (s.pc + 228) else s.advancePC) := by
  rfl

theorem effect2 (base : Word) (s : State) (allow : s.mem.canRead (reg s 0 + 944) 8 = true) :
    run base 2 s = ((putReg s 8 (s.mem.read64 (reg s 0 + 944))).advancePC) := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect3 (base : Word) (s : State) :
    run base 3 s = ((putReg s 12 ((reg s 1) - (reg s 8))).advancePC) := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry, State.writeReg64]

theorem effect4 (base : Word) (s : State) :
    run base 4 s = ((putReg s 12 ((reg s 12) - 16)).advancePC) := by
  have carry (v : Word) : (AddWithCarry64 v (18446744073709551599#64) true).1 = v - 16 := subtractCarry v 16
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry, State.writeReg64, carry]

theorem effect5 (base : Word) (s : State) :
    run base 5 s = ((putReg s 8 ((reg s 0) + (reg s 8))).advancePC) := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry, State.writeReg64]

theorem effect6 (base : Word) (s : State) (allow : s.mem.canRead (reg s 0 + 952) 8 = true) :
    run base 6 s = ((putReg s 10 (s.mem.read64 (reg s 0 + 952))).advancePC) := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect7 (base : Word) (s : State) :
    run base 7 s = ((putReg s 10 (reverseBits (reg s 10))).advancePC) := by
  rfl

theorem effect8 (base : Word) (s : State) :
    run base 8 s = ((putReg s 10 (BitVec.ofNat 64 (countLeadingZeros (reg s 10)))).advancePC) := by
  rfl

theorem effect9 (base : Word) (s : State) :
    run base 9 s = ((putReg s 13 ((reg s 0) + 968)).advancePC) := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry, State.writeReg64]

theorem effect10 (base : Word) (s : State) :
    run base 10 s = ((putReg s 14 ((reg s 8) + (reg s 12))).advancePC) := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry, State.writeReg64]

theorem effect11 (base : Word) (s : State) (allow : s.mem.canRead (reg s 14) 4 = true) :
    run base 11 s = ((putReg s 9 ((s.mem.read32 (reg s 14)).zeroExtend 64)).advancePC) := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect12 (base : Word) (s : State) :
    run base 12 s = ((putReg s 15 1).advancePC) := by
  rfl

theorem effect13 (base : Word) (s : State) :
    run base 13 s = ((putReg s 15 (reg s 15 <<< ((reg s 9).toNat % 64))).advancePC) := by
  rfl

theorem effect14 (base : Word) (s : State) (allow : s.mem.canRead (reg s 0 + 960) 8 = true) :
    run base 14 s = ((putReg s 16 (s.mem.read64 (reg s 0 + 960))).advancePC) := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect15 (base : Word) (s : State) :
    run base 15 s = ((putReg s 16 ((reg s 16) - (reg s 15))).advancePC) := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry, State.writeReg64]

theorem effect16 (base : Word) (s : State) (allow : s.mem.canWrite (reg s 0 + 960) 8 = true) :
    run base 16 s = ((s.setMem (s.mem.write64 (reg s 0 + 960) (reg s 16))).advancePC) := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect17 (base : Word) (s : State) :
    run base 17 s = ((s.setPState (compareFlags (reg s 9) (reg s 10))).advancePC) := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry, State.writeReg64]

theorem effect18 (base : Word) (s : State) :
    run base 18 s = (branchOn s .CS 108) := by
  rfl

theorem effect19 (base : Word) (s : State) :
    run base 19 s = ((putReg s 15 1).advancePC) := by
  rfl

theorem effect20 (base : Word) (s : State) :
    run base 20 s = ((putReg s 15 (reg s 15 <<< ((reg s 9).toNat % 64))).advancePC) := by
  rfl

theorem effect21 (base : Word) (s : State) :
    run base 21 s = ((putReg s 15 (reg s 12 ^^^ reg s 15)).advancePC) := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalLogical, shiftVal, shift64, State.readReg, State.readReg64, State.writeReg]

theorem effect22 (base : Word) (s : State) :
    run base 22 s = ((putReg s 16 ((reg s 8) + (reg s 15))).advancePC) := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry, State.writeReg64]

theorem effect23 (base : Word) (s : State) (allow : s.mem.canRead (reg s 16 + 4) 4 = true) :
    run base 23 s = ((putReg s 17 ((s.mem.read32 (reg s 16 + 4)).zeroExtend 64)).advancePC) := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect24 (base : Word) (s : State) :
    run base 24 s = (if s.readReg .W32 (.gpr 17) == 0 then s.setPC (s.pc + 84) else s.advancePC) := by
  rfl

theorem effect25 (base : Word) (s : State) (allow : s.mem.canRead (reg s 16) 4 = true) :
    run base 25 s = ((putReg s 17 ((s.mem.read32 (reg s 16)).zeroExtend 64)).advancePC) := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect26 (base : Word) (s : State) :
    run base 26 s = ((s.setPState (compareFlags (reg s 17) (reg s 9))).advancePC) := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry, State.writeReg64]

theorem effect27 (base : Word) (s : State) :
    run base 27 s = (branchOn s .NE 72) := by
  rfl

theorem effect28 (base : Word) (s : State) (allow : s.mem.canRead (reg s 16 + 8) 8 = true) :
    run base 28 s = ((putReg s 1 (s.mem.read64 (reg s 16 + 8))).advancePC) := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect29 (base : Word) (s : State) (allow : s.mem.canRead (reg s 16 + 16) 8 = true) :
    run base 29 s = ((putReg s 2 (s.mem.read64 (reg s 16 + 16))).advancePC) := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect30 (base : Word) (s : State) :
    run base 30 s = ((s.setPState (AddWithCarry64 (reg s 2) 1 false).2).advancePC) := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry, State.writeReg64]

theorem effect31 (base : Word) (s : State) :
    run base 31 s = (branchOn s .EQ 16) := by
  rfl

theorem effect32 (base : Word) (s : State) :
    run base 32 s = ((putReg s 3 ((reg s 8) + (reg s 2))).advancePC) := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry, State.writeReg64]

theorem effect33 (base : Word) (s : State) (allow : s.mem.canWrite (reg s 3 + 8) 8 = true) :
    run base 33 s = ((s.setMem (s.mem.write64 (reg s 3 + 8) (reg s 1))).advancePC) := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect34 (base : Word) (s : State) :
    run base 34 s = (s.setPC (s.pc + 8)) := by
  rfl

theorem effect35 (base : Word) (s : State) (allow : s.mem.canWrite (reg s 13 + (reg s 9 <<< 3)) 8 = true) :
    run base 35 s = ((s.setMem (s.mem.write64 (reg s 13 + (reg s 9 <<< 3)) (reg s 1))).advancePC) := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect36 (base : Word) (s : State) :
    run base 36 s = ((s.setPState (AddWithCarry64 (reg s 1) 1 false).2).advancePC) := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry, State.writeReg64]

theorem effect37 (base : Word) (s : State) :
    run base 37 s = (branchOn s .EQ 12) := by
  rfl

theorem effect38 (base : Word) (s : State) :
    run base 38 s = ((putReg s 3 ((reg s 8) + (reg s 1))).advancePC) := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry, State.writeReg64]

theorem effect39 (base : Word) (s : State) (allow : s.mem.canWrite (reg s 3 + 16) 8 = true) :
    run base 39 s = ((s.setMem (s.mem.write64 (reg s 3 + 16) (reg s 2))).advancePC) := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect40 (base : Word) (s : State) (allow : s.mem.canWrite (reg s 16 + 4) 4 = true) :
    run base 40 s = ((s.setMem (s.mem.write32 (reg s 16 + 4) 0)).advancePC) := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect41 (base : Word) (s : State) :
    run base 41 s = ((s.setPState (compareFlags (reg s 15) (reg s 12))).advancePC) := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry, State.writeReg64]

theorem effect42 (base : Word) (s : State) :
    run base 42 s = ((putReg s 12 (if ConditionHolds .CC s.pstate then reg s 15 else reg s 12)).advancePC) := by
  rfl

theorem effect43 (base : Word) (s : State) :
    run base 43 s = ((putReg s 9 ((reg s 9) + 1)).advancePC) := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry, State.writeReg64]

theorem effect44 (base : Word) (s : State) :
    run base 44 s = (s.setPC (s.pc + (-108))) := by
  rfl

theorem effect45 (base : Word) (s : State) :
    run base 45 s = ((putReg s 14 ((reg s 8) + (reg s 12))).advancePC) := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry, State.writeReg64]

theorem effect46 (base : Word) (s : State) (allow : s.mem.canWrite (reg s 14) 4 = true) :
    run base 46 s = ((s.setMem (s.mem.write32 (reg s 14) ((reg s 9).setWidth 32))).advancePC) := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect47 (base : Word) (s : State) :
    run base 47 s = ((putReg s 17 1).advancePC) := by
  rfl

theorem effect48 (base : Word) (s : State) (allow : s.mem.canWrite (reg s 14 + 4) 4 = true) :
    run base 48 s = ((s.setMem (s.mem.write32 (reg s 14 + 4) ((reg s 17).setWidth 32))).advancePC) := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect49 (base : Word) (s : State) (allow : s.mem.canRead (reg s 13 + (reg s 9 <<< 3)) 8 = true) :
    run base 49 s = ((putReg s 17 (s.mem.read64 (reg s 13 + (reg s 9 <<< 3)))).advancePC) := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect50 (base : Word) (s : State) (allow : s.mem.canWrite (reg s 14 + 8) 8 = true) :
    run base 50 s = ((s.setMem (s.mem.write64 (reg s 14 + 8) (reg s 17))).advancePC) := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect51 (base : Word) (s : State) :
    run base 51 s = ((putReg s 1 (-1)).advancePC) := by
  rfl

theorem effect52 (base : Word) (s : State) (allow : s.mem.canWrite (reg s 14 + 16) 8 = true) :
    run base 52 s = ((s.setMem (s.mem.write64 (reg s 14 + 16) (reg s 1))).advancePC) := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect53 (base : Word) (s : State) :
    run base 53 s = ((s.setPState (AddWithCarry64 (reg s 17) 1 false).2).advancePC) := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry, State.writeReg64]

theorem effect54 (base : Word) (s : State) :
    run base 54 s = (branchOn s .EQ 12) := by
  rfl

theorem effect55 (base : Word) (s : State) :
    run base 55 s = ((putReg s 1 ((reg s 8) + (reg s 17))).advancePC) := by
  simp [run, instructions, putReg, reg, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, State.readReg, State.writeReg, addCarry, subtractCarry, State.writeReg64]

theorem effect56 (base : Word) (s : State) (allow : s.mem.canWrite (reg s 1 + 16) 8 = true) :
    run base 56 s = ((s.setMem (s.mem.write64 (reg s 1 + 16) (reg s 12))).advancePC) := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect57 (base : Word) (s : State) (allow : s.mem.canWrite (reg s 13 + (reg s 9 <<< 3)) 8 = true) :
    run base 57 s = ((s.setMem (s.mem.write64 (reg s 13 + (reg s 9 <<< 3)) (reg s 12))).advancePC) := by
  simp [reg, State.readReg64] at allow
  simp [run, instructions, putReg, reg, extendVal, State.readReg64, Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized, Memory.writeSized, allow, State.readReg, State.writeReg]

theorem effect58 (base : Word) (s : State) :
    run base 58 s = ((putReg s 0 0).advancePC) := by
  rfl

theorem effect59 (base : Word) (s : State) :
    run base 59 s = (s.setPC (reg s 30)) := by
  rfl

end Quic.HeapFree.ARM64
