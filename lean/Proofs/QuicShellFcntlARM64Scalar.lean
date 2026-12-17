import Proofs.QuicShellFcntlARM64Fetch

namespace Quic.ShellFcntl.ARM64
open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

variable {l : Load .macosArm} {p : Key} {s t u : State} {es : List Event}


set_option linter.unusedSimpArgs false

def op0 (s : State) : State :=
  {s with sp := s.sp-16, mem := (s.mem.write64 (s.sp-16) (reg s 29)).write64 (s.sp-16+8) (reg s 30), pc := s.pc+4}

theorem op0_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp-16) 8 = true)
    (h2 : s.mem.canWrite (s.sp-16+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-16))) s = op0 s := by
  simp [BitVec.sub_eq_add_neg] at h1 h2
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op0, h0, h1, h2]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op1 (s : State) : State :=
  {s with regs := s.regs.write 29 (s.sp), pc := s.pc+4}

theorem op1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) s = op1 s := by
  first | rfl | simp [op1, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def op2 (s : State) : State :=
  {s with sp := s.sp-16, pc := s.pc+4}

theorem op2_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB .sp .sp 16 false) s = op2 s := by
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op2]
  rw [← BitVec.add_assoc,BitVec.add_comm];rfl

def op3 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+8) (reg s 1), pc := s.pc+4}

theorem op3_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+8) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 1) (.Offset .sp 8)) s = op3 s := by
  try simp [reg, BitVec.sub_eq_add_neg] at h0 h1
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op3, h0, h1]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op4 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.mem.read64 (reg s 0+16)), pc := s.pc+4}

theorem op4_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 0+16) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 0) 16)) s = op4 s := by
  try simp [reg, BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op4, h0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op5 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.mem.read64 (reg s 0+8)), pc := s.pc+4}

theorem op5_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 0+8) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 0) 8)) s = op5 s := by
  try simp [reg, BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op5, h0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op6 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (reg s 0)), pc := s.pc+4}

theorem op6_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 0) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 0) 0)) s = op6 s := by
  try simp [reg, BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op6, h0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op7 (s : State) : State :=
  {s with mem := s.mem.write64 s.sp (reg s 2), pc := s.pc+4}

theorem op7_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite s.sp 8 = true) :
    pr.evalInst (.str .X64 (.gpr 2) (.Offset .sp 0)) s = op7 s := by
  try simp [reg, BitVec.sub_eq_add_neg] at h0 h1
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op7, h0, h1]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op8 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+34380}

theorem op8_eq (pr : Program) (s : State) :
    pr.evalInst (.bl 34380) s = op8 s := by
  first | rfl | simp [op8, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def op9 (s : State) : State :=
  {s with regs := s.regs.write 16 ((s.pc &&& 0xfffffffffffff000#64)+49152), pc := s.pc+4}

theorem op9_eq (pr : Program) (s : State) :
    pr.evalInst (.adr true (.gpr 16) 49152) s = op9 s := by
  first | rfl | simp [op9, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def op10 (s : State) : State :=
  {s with regs := s.regs.write 16 (s.mem.read64 (reg s 16+168)), pc := s.pc+4}

theorem op10_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 16+168) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 168)) s = op10 s := by
  try simp [reg, BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op10, h0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op11 (s : State) : State :=
  {s with pc := reg s 16}

theorem op11_eq (pr : Program) (s : State) :
    pr.evalInst (.br (.gpr 16)) s = op11 s := by
  first | rfl | simp [op11, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def op12 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (s.sp+8)), pc := s.pc+4}

theorem op12_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+8) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 8)) s = op12 s := by
  try simp [reg, BitVec.sub_eq_add_neg] at h0 h1
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op12, h0, h1]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op13 (s : State) : State :=
  {s with regs := s.regs.write 0 (((reg s 0).setWidth 32).setWidth 64), pc := s.pc+4}

theorem op13_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W32 .ORR (.gpr 0) .xzr (.gpr 0) .LSL 0) s = op13 s := by
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op13]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op14 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 9) (reg s 0), pc := s.pc+4}

theorem op14_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 9) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 0) (.Offset (.gpr 9) 0)) s = op14 s := by
  try simp [reg, BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op14, h0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op15 (s : State) : State :=
  {s with regs := s.regs.write 0 (0), pc := s.pc+4}

theorem op15_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) s = op15 s := by
  first | rfl | simp [op15, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def op16 (s : State) : State :=
  {s with sp := s.sp+16, pc := s.pc+4}

theorem op16_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .sp .sp 16 false) s = op16 s := by
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op16]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op17 (s : State) : State :=
  {s with sp := s.sp+16, regs := (s.regs.write 29 (s.mem.read64 s.sp)).write 30 (s.mem.read64 (s.sp+8)), pc := s.pc+4}

theorem op17_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead s.sp 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 16)) s = op17 s := by
  simp [BitVec.sub_eq_add_neg] at h1 h2
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op17, h0, h1, h2]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op18 (s : State) : State :=
  {s with pc := reg s 30}

theorem op18_eq (pr : Program) (s : State) :
    pr.evalInst (.ret (.gpr 30)) s = op18 s := by
  first | rfl | simp [op18, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

end Quic.ShellFcntl.ARM64
