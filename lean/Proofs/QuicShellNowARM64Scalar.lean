import Proofs.QuicShellNowARM64Fetch

namespace Quic.ShellNow.ARM64
open Quic.Baseline
open Quic.Winsock (plus reads)
open Quic.Winsock.ARM64 (observe words Executable reg Preserved ABI)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

variable {l : Load .windowsArm} {p : Key} {s t u : State} {es : List Event}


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
    execAddSubImm, execAddSubShift, execDataProc2, execDataProc3, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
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
  {s with sp := s.sp-32, pc := s.pc+4}

theorem op2_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB .sp .sp 32 false) s = op2 s := by
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, execAddSubShift, execDataProc2, execDataProc3, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op2]
  rw [← BitVec.add_assoc,BitVec.add_comm];rfl

def op3 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+16) (reg s 0), pc := s.pc+4}

theorem op3_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+16) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 0) (.Offset .sp 16)) s = op3 s := by
  try simp [reg, BitVec.sub_eq_add_neg] at h0 h1
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, execAddSubShift, execDataProc2, execDataProc3, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op3, h0, h1]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op4 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.sp), pc := s.pc+4}

theorem op4_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) .sp 0 false) s = op4 s := by
  first | rfl | simp [op4, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def op5 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+3956}

theorem op5_eq (pr : Program) (s : State) :
    pr.evalInst (.bl 3956) s = op5 s := by
  first | rfl | simp [op5, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def op6 (s : State) : State :=
  {s with regs := s.regs.write 16 ((s.pc &&& 0xfffffffffffff000#64)+4096), pc := s.pc+4}

theorem op6_eq (pr : Program) (s : State) :
    pr.evalInst (.adr true (.gpr 16) 4096) s = op6 s := by
  first | rfl | simp [op6, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def op7 (s : State) : State :=
  {s with regs := s.regs.write 16 (s.mem.read64 (reg s 16+3000)), pc := s.pc+4}

theorem op7_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 16+3000) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3000)) s = op7 s := by
  try simp [reg, BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, execAddSubShift, execDataProc2, execDataProc3, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op7, h0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op8 (s : State) : State :=
  {s with pc := reg s 16}

theorem op8_eq (pr : Program) (s : State) :
    pr.evalInst (.br (.gpr 16)) s = op8 s := by
  first | rfl | simp [op8, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def op9 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.sp+8), pc := s.pc+4}

theorem op9_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) .sp 8 false) s = op9 s := by
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, execAddSubShift, execDataProc2, execDataProc3, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op9]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op10 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+3960}

theorem op10_eq (pr : Program) (s : State) :
    pr.evalInst (.bl 3960) s = op10 s := by
  first | rfl | simp [op10, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def op11 (s : State) : State :=
  {s with regs := s.regs.write 16 ((s.pc &&& 0xfffffffffffff000#64)+4096), pc := s.pc+4}

theorem op11_eq (pr : Program) (s : State) :
    pr.evalInst (.adr true (.gpr 16) 4096) s = op11 s := by
  first | rfl | simp [op11, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def op12 (s : State) : State :=
  {s with regs := s.regs.write 16 (s.mem.read64 (reg s 16+3008)), pc := s.pc+4}

theorem op12_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 16+3008) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3008)) s = op12 s := by
  try simp [reg, BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, execAddSubShift, execDataProc2, execDataProc3, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op12, h0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op13 (s : State) : State :=
  {s with pc := reg s 16}

theorem op13_eq (pr : Program) (s : State) :
    pr.evalInst (.br (.gpr 16)) s = op13 s := by
  first | rfl | simp [op13, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def op14 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 s.sp), pc := s.pc+4}

theorem op14_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead s.sp 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 0)) s = op14 s := by
  try simp [reg, BitVec.sub_eq_add_neg] at h0 h1
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, execAddSubShift, execDataProc2, execDataProc3, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op14, h0, h1]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op15 (s : State) : State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (s.sp+8)), pc := s.pc+4}

theorem op15_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+8) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 10) (.Offset .sp 8)) s = op15 s := by
  try simp [reg, BitVec.sub_eq_add_neg] at h0 h1
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, execAddSubShift, execDataProc2, execDataProc3, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op15, h0, h1]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op16 (s : State) : State :=
  {s with regs := s.regs.write 11 (if reg s 10 == 0 then 0 else reg s 9 / reg s 10), pc := s.pc+4}

theorem op16_eq (pr : Program) (s : State) :
    pr.evalInst (.dataProc2 .W64 .UDIV (.gpr 11) (.gpr 9) (.gpr 10)) s = op16 s := by
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, execAddSubShift, execDataProc2, execDataProc3, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op16]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op17 (s : State) : State :=
  {s with regs := s.regs.write 12 (reg s 9 - reg s 11 * reg s 10), pc := s.pc+4}

theorem op17_eq (pr : Program) (s : State) :
    pr.evalInst (.dataProc3 .W64 .MSUB (.gpr 12) (.gpr 11) (.gpr 10) (.gpr 9)) s = op17 s := by
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, execAddSubShift, execDataProc2, execDataProc3, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op17]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op18 (s : State) : State :=
  {s with regs := s.regs.write 13 (16960), pc := s.pc+4}

theorem op18_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 13) 16960 0) s = op18 s := by
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, execAddSubShift, execDataProc2, execDataProc3, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op18]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op19 (s : State) : State :=
  {s with regs := s.regs.write 13 ((reg s 13 &&& 0xffffffff0000ffff#64) ||| 983040), pc := s.pc+4}

theorem op19_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 13) 15 16) s = op19 s := by
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, execAddSubShift, execDataProc2, execDataProc3, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op19]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op20 (s : State) : State :=
  {s with regs := s.regs.write 11 (reg s 11 * reg s 13), pc := s.pc+4}

theorem op20_eq (pr : Program) (s : State) :
    pr.evalInst (.dataProc3 .W64 .MADD (.gpr 11) (.gpr 11) (.gpr 13) .xzr) s = op20 s := by
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, execAddSubShift, execDataProc2, execDataProc3, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op20]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op21 (s : State) : State :=
  {s with regs := s.regs.write 12 (reg s 12 * reg s 13), pc := s.pc+4}

theorem op21_eq (pr : Program) (s : State) :
    pr.evalInst (.dataProc3 .W64 .MADD (.gpr 12) (.gpr 12) (.gpr 13) .xzr) s = op21 s := by
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, execAddSubShift, execDataProc2, execDataProc3, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op21]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op22 (s : State) : State :=
  {s with regs := s.regs.write 12 (if reg s 10 == 0 then 0 else reg s 12 / reg s 10), pc := s.pc+4}

theorem op22_eq (pr : Program) (s : State) :
    pr.evalInst (.dataProc2 .W64 .UDIV (.gpr 12) (.gpr 12) (.gpr 10)) s = op22 s := by
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, execAddSubShift, execDataProc2, execDataProc3, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op22]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op23 (s : State) : State :=
  {s with regs := s.regs.write 11 (reg s 11 + reg s 12), pc := s.pc+4}

theorem op23_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 11) (.gpr 11) (.gpr 12) .LSL 0) s = op23 s := by
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, execAddSubShift, execDataProc2, execDataProc3, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op23]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op24 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (s.sp+16)), pc := s.pc+4}

theorem op24_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 16)) s = op24 s := by
  try simp [reg, BitVec.sub_eq_add_neg] at h0 h1
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, execAddSubShift, execDataProc2, execDataProc3, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op24, h0, h1]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op25 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 9) (reg s 11), pc := s.pc+4}

theorem op25_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 9) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 11) (.Offset (.gpr 9) 0)) s = op25 s := by
  try simp [reg, BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, execAddSubShift, execDataProc2, execDataProc3, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op25, h0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op26 (s : State) : State :=
  {s with regs := s.regs.write 0 (0), pc := s.pc+4}

theorem op26_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) s = op26 s := by
  first | rfl | simp [op26, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def op27 (s : State) : State :=
  {s with sp := s.sp+32, pc := s.pc+4}

theorem op27_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .sp .sp 32 false) s = op27 s := by
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, execAddSubShift, execDataProc2, execDataProc3, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op27]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op28 (s : State) : State :=
  {s with sp := s.sp+16, regs := (s.regs.write 29 (s.mem.read64 s.sp)).write 30 (s.mem.read64 (s.sp+8)), pc := s.pc+4}

theorem op28_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead s.sp 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 16)) s = op28 s := by
  simp [BitVec.sub_eq_add_neg] at h1 h2
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, execAddSubShift, execDataProc2, execDataProc3, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, op28, h0, h1, h2]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op29 (s : State) : State :=
  {s with pc := reg s 30}

theorem op29_eq (pr : Program) (s : State) :
    pr.evalInst (.ret (.gpr 30)) s = op29 s := by
  first | rfl | simp [op29, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

end Quic.ShellNow.ARM64
