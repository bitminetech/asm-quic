import Expected.QuicShellTimeARM64Engine

namespace Quic.ShellTime.ARM64
open Quic.Baseline
open Arm64

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

def opa9b97bfd (s : State) : State :=
  {s with sp := s.sp-112, mem := (s.mem.write64 (s.sp-112) (reg s 29)).write64 (s.sp-112+8) (reg s 30), pc := s.pc+4}

theorem opa9b97bfd_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp-112) 8 = true)
    (h2 : s.mem.canWrite (s.sp-112+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-112))) s = opa9b97bfd s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0 h1 h2
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opa9b97bfd,h0,h1,h2]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op910003fd (s : State) : State :=
  {s with regs := s.regs.write 29 (s.sp), pc := s.pc+4}

theorem op910003fd_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) s = op910003fd s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op910003fd]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opa90153f3 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+16) (reg s 19)).write64 (s.sp+16+8) (reg s 20), pc := s.pc+4}

theorem opa90153f3_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+16) 8 = true)
    (h2 : s.mem.canWrite (s.sp+16+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) s = opa90153f3 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0 h1 h2
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opa90153f3,h0,h1,h2]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opa9025bf5 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+32) (reg s 21)).write64 (s.sp+32+8) (reg s 22), pc := s.pc+4}

theorem opa9025bf5_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+32) 8 = true)
    (h2 : s.mem.canWrite (s.sp+32+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) s = opa9025bf5 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0 h1 h2
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opa9025bf5,h0,h1,h2]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opa90363f7 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+48) (reg s 23)).write64 (s.sp+48+8) (reg s 24), pc := s.pc+4}

theorem opa90363f7_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+48) 8 = true)
    (h2 : s.mem.canWrite (s.sp+48+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) s = opa90363f7 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0 h1 h2
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opa90363f7,h0,h1,h2]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opa9046bf9 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+64) (reg s 25)).write64 (s.sp+64+8) (reg s 26), pc := s.pc+4}

theorem opa9046bf9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+64) 8 = true)
    (h2 : s.mem.canWrite (s.sp+64+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) s = opa9046bf9 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0 h1 h2
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opa9046bf9,h0,h1,h2]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opa90573fb (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+80) (reg s 27)).write64 (s.sp+80+8) (reg s 28), pc := s.pc+4}

theorem opa90573fb_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+80) 8 = true)
    (h2 : s.mem.canWrite (s.sp+80+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) s = opa90573fb s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0 h1 h2
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opa90573fb,h0,h1,h2]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opaa0003f3 (s : State) : State :=
  {s with regs := s.regs.write 19 (reg s 0), pc := s.pc+4}

theorem opaa0003f3_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) s = opaa0003f3 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opaa0003f3]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opd2800020 (s : State) : State :=
  {s with regs := s.regs.write 0 (1), pc := s.pc+4}

theorem opd2800020_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 1 0) s = opd2800020 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd2800020]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def op910183e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp + 96), pc := s.pc+4}

theorem op910183e1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) s = op910183e1 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op910183e1]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opd2800e28 (s : State) : State :=
  {s with regs := s.regs.write 8 (113), pc := s.pc+4}

theorem opd2800e28_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 8) 113 0) s = opd2800e28 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd2800e28]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opf100001f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 0) (~~~0#64) true).2, pc := s.pc+4}

theorem opf100001f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 0) 0 false) s = opf100001f s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf100001f]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def op54000421 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+132} else {s with pc := s.pc+4}

theorem op54000421_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 132) s = op54000421 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op54000421]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opa9462be9 (s : State) : State :=
  {s with regs := (s.regs.write 9 (s.mem.read64 (s.sp+96))).write 10 (s.mem.read64 (s.sp+96+8)), pc := s.pc+4}

theorem opa9462be9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+96) 8 = true)
    (h2 : s.mem.canRead (s.sp+96+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset .sp 96)) s = opa9462be9 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0 h1 h2
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opa9462be9,h0,h1,h2]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opd288480b (s : State) : State :=
  {s with regs := s.regs.write 11 (16960), pc := s.pc+4}

theorem opd288480b_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 11) 16960 0) s = opd288480b s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd288480b]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opf2a001eb (s : State) : State :=
  {s with regs := s.regs.write 11 ((reg s 11 &&& ~~~(65535#64 <<< 16)) ||| (15#64 <<< 16)), pc := s.pc+4}

theorem opf2a001eb_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 11) 15 16) s = opf2a001eb s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf2a001eb]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def op9b0b7d29 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 9 * reg s 11), pc := s.pc+4}

theorem op9b0b7d29_eq (pr : Program) (s : State) :
    pr.evalInst (.dataProc3 .W64 .MADD (.gpr 9) (.gpr 9) (.gpr 11) .xzr) s = op9b0b7d29 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op9b0b7d29]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opd2807d0c (s : State) : State :=
  {s with regs := s.regs.write 12 (1000), pc := s.pc+4}

theorem opd2807d0c_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 12) 1000 0) s = opd2807d0c s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd2807d0c]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def op9acc094a (s : State) : State :=
  {s with regs := s.regs.write 10 (if reg s 12 == 0 then 0 else reg s 10 / reg s 12), pc := s.pc+4}

theorem op9acc094a_eq (pr : Program) (s : State) :
    pr.evalInst (.dataProc2 .W64 .UDIV (.gpr 10) (.gpr 10) (.gpr 12)) s = op9acc094a s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op9acc094a]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def op8b0a0129 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 9 + reg s 10), pc := s.pc+4}

theorem op8b0a0129_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) s = op8b0a0129 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op8b0a0129]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opf9000269 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 19+0) (reg s 9), pc := s.pc+4}

theorem opf9000269_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 19+0) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 19) 0)) s = opf9000269 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf9000269,h0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opd2800000 (s : State) : State :=
  {s with regs := s.regs.write 0 (0), pc := s.pc+4}

theorem opd2800000_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) s = opd2800000 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd2800000]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def op54000261 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+76} else {s with pc := s.pc+4}

theorem op54000261_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 76) s = op54000261 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op54000261]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opf94033e9 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (s.sp+96)), pc := s.pc+4}

theorem opf94033e9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+96) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 96)) s = opf94033e9 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0 h1
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf94033e9,h0,h1]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opf9000669 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 19+8) (reg s 9), pc := s.pc+4}

theorem opf9000669_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 19+8) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 19) 8)) s = opf9000669 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf9000669,h0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opd2800014 (s : State) : State :=
  {s with regs := s.regs.write 20 (0), pc := s.pc+4}

theorem opd2800014_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 20) 0 0) s = opd2800014 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd2800014]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opf100829f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 20) (~~~32#64) true).2, pc := s.pc+4}

theorem opf100829f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 20) 32 false) s = opf100829f s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf100829f]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def op54000182 (s : State) : State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+48} else {s with pc := s.pc+4}

theorem op54000182_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CS 48) s = op54000182 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op54000182]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def op91004260 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 19 + 16), pc := s.pc+4}

theorem op91004260_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) (.gpr 19) 16 false) s = op91004260 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op91004260]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op8b140000 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 0 + reg s 20), pc := s.pc+4}

theorem op8b140000_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 0) (.gpr 0) (.gpr 20) .LSL 0) s = op8b140000 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op8b140000]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opd2800401 (s : State) : State :=
  {s with regs := s.regs.write 1 (32), pc := s.pc+4}

theorem opd2800401_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 1) 32 0) s = opd2800401 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd2800401]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opcb140021 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 1 - reg s 20), pc := s.pc+4}

theorem opcb140021_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 1) (.gpr 1) (.gpr 20) .LSL 0) s = opcb140021 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opcb140021]
  all_goals try rfl
  all_goals simp only [BitVec.neg_eq_not_add]; congr 1; ac_rfl

def opd2800002 (s : State) : State :=
  {s with regs := s.regs.write 2 (0), pc := s.pc+4}

theorem opd2800002_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 2) 0 0) s = opd2800002 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd2800002]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opd28022c8 (s : State) : State :=
  {s with regs := s.regs.write 8 (278), pc := s.pc+4}

theorem opd28022c8_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 8) 278 0) s = opd28022c8 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd28022c8]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def op540000ad (s : State) : State :=
  if ConditionHolds .LE s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op540000ad_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .LE 20) s = op540000ad s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op540000ad]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def op8b000294 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 20 + reg s 0), pc := s.pc+4}

theorem op8b000294_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 20) (.gpr 20) (.gpr 0) .LSL 0) s = op8b000294 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op8b000294]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op17fffff4 (s : State) : State :=
  {s with pc := s.pc+(-48)}

theorem op17fffff4_eq (pr : Program) (s : State) :
    pr.evalInst (.b (-48)) s = op17fffff4 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op17fffff4]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def op14000002 (s : State) : State :=
  {s with pc := s.pc+8}

theorem op14000002_eq (pr : Program) (s : State) :
    pr.evalInst (.b 8) s = op14000002 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op14000002]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opd2800120 (s : State) : State :=
  {s with regs := s.regs.write 0 (9), pc := s.pc+4}

theorem opd2800120_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 9 0) s = opd2800120 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd2800120]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opa94573fb (s : State) : State :=
  {s with regs := (s.regs.write 27 (s.mem.read64 (s.sp+80))).write 28 (s.mem.read64 (s.sp+80+8)), pc := s.pc+4}

theorem opa94573fb_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+80) 8 = true)
    (h2 : s.mem.canRead (s.sp+80+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) s = opa94573fb s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0 h1 h2
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opa94573fb,h0,h1,h2]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opa9446bf9 (s : State) : State :=
  {s with regs := (s.regs.write 25 (s.mem.read64 (s.sp+64))).write 26 (s.mem.read64 (s.sp+64+8)), pc := s.pc+4}

theorem opa9446bf9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+64) 8 = true)
    (h2 : s.mem.canRead (s.sp+64+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) s = opa9446bf9 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0 h1 h2
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opa9446bf9,h0,h1,h2]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opa94363f7 (s : State) : State :=
  {s with regs := (s.regs.write 23 (s.mem.read64 (s.sp+48))).write 24 (s.mem.read64 (s.sp+48+8)), pc := s.pc+4}

theorem opa94363f7_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+48) 8 = true)
    (h2 : s.mem.canRead (s.sp+48+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) s = opa94363f7 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0 h1 h2
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opa94363f7,h0,h1,h2]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opa9425bf5 (s : State) : State :=
  {s with regs := (s.regs.write 21 (s.mem.read64 (s.sp+32))).write 22 (s.mem.read64 (s.sp+32+8)), pc := s.pc+4}

theorem opa9425bf5_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true)
    (h2 : s.mem.canRead (s.sp+32+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) s = opa9425bf5 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0 h1 h2
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opa9425bf5,h0,h1,h2]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opa94153f3 (s : State) : State :=
  {s with regs := (s.regs.write 19 (s.mem.read64 (s.sp+16))).write 20 (s.mem.read64 (s.sp+16+8)), pc := s.pc+4}

theorem opa94153f3_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true)
    (h2 : s.mem.canRead (s.sp+16+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) s = opa94153f3 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0 h1 h2
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opa94153f3,h0,h1,h2]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opa8c77bfd (s : State) : State :=
  {s with sp := s.sp+112, regs := (s.regs.write 29 (s.mem.read64 (s.sp))).write 30 (s.mem.read64 (s.sp+8)), pc := s.pc+4}

theorem opa8c77bfd_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp) 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 112)) s = opa8c77bfd s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0 h1 h2
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opa8c77bfd,h0,h1,h2]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opd65f03c0 (s : State) : State :=
  {s with pc := reg s 30}

theorem opd65f03c0_eq (pr : Program) (s : State) :
    pr.evalInst (.ret (.gpr 30)) s = opd65f03c0 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd65f03c0]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opa9ba7bfd (s : State) : State :=
  {s with sp := s.sp-96, mem := (s.mem.write64 (s.sp-96) (reg s 29)).write64 (s.sp-96+8) (reg s 30), pc := s.pc+4}

theorem opa9ba7bfd_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp-96) 8 = true)
    (h2 : s.mem.canWrite (s.sp-96+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-96))) s = opa9ba7bfd s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0 h1 h2
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opa9ba7bfd,h0,h1,h2]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opd2800134 (s : State) : State :=
  {s with regs := s.regs.write 20 (9), pc := s.pc+4}

theorem opd2800134_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 20) 9 0) s = opd2800134 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd2800134]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def op528000c0 (s : State) : State :=
  {s with regs := s.regs.write 0 (6), pc := s.pc+4}

theorem op528000c0_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W32 .MOVZ (.gpr 0) 6 0) s = op528000c0 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op528000c0]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def op94002005 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+32788}

theorem op94002005_eq (pr : Program) (s : State) :
    pr.evalInst (.bl 32788) s = op94002005 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op94002005]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opb4000200 (s : State) : State :=
  if (reg s 0 == 0#64) then {s with pc := s.pc+64} else {s with pc := s.pc+4}

theorem opb4000200_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 0) 64) s = opb4000200 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opb4000200]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opd2807d09 (s : State) : State :=
  {s with regs := s.regs.write 9 (1000), pc := s.pc+4}

theorem opd2807d09_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 1000 0) s = opd2807d09 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd2807d09]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def op9ac90800 (s : State) : State :=
  {s with regs := s.regs.write 0 (if reg s 9 == 0 then 0 else reg s 0 / reg s 9), pc := s.pc+4}

theorem op9ac90800_eq (pr : Program) (s : State) :
    pr.evalInst (.dataProc2 .W64 .UDIV (.gpr 0) (.gpr 0) (.gpr 9)) s = op9ac90800 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op9ac90800]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opf9000260 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 19+0) (reg s 0), pc := s.pc+4}

theorem opf9000260_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 19+0) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 0) (.Offset (.gpr 19) 0)) s = opf9000260 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf9000260,h0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op52800000 (s : State) : State :=
  {s with regs := s.regs.write 0 (0), pc := s.pc+4}

theorem op52800000_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W32 .MOVZ (.gpr 0) 0 0) s = op52800000 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op52800000]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def op94001fff (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+32764}

theorem op94001fff_eq (pr : Program) (s : State) :
    pr.evalInst (.bl 32764) s = op94001fff s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op94001fff]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opb4000140 (s : State) : State :=
  if (reg s 0 == 0#64) then {s with pc := s.pc+40} else {s with pc := s.pc+4}

theorem opb4000140_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 0) 40) s = opb4000140 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opb4000140]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opd2994009 (s : State) : State :=
  {s with regs := s.regs.write 9 (51712), pc := s.pc+4}

theorem opd2994009_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 51712 0) s = opd2994009 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd2994009]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opf2a77349 (s : State) : State :=
  {s with regs := s.regs.write 9 ((reg s 9 &&& ~~~(65535#64 <<< 16)) ||| (15258#64 <<< 16)), pc := s.pc+4}

theorem opf2a77349_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 9) 15258 16) s = opf2a77349 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf2a77349]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opf9000660 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 19+8) (reg s 0), pc := s.pc+4}

theorem opf9000660_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 19+8) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 0) (.Offset (.gpr 19) 8)) s = opf9000660 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf9000660,h0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op94001ff4 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+32720}

theorem op94001ff4_eq (pr : Program) (s : State) :
    pr.evalInst (.bl 32720) s = op94001ff4 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op94001ff4]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def op35000040 (s : State) : State :=
  if ((((reg s 0).setWidth 32).setWidth 64 == 0#64) != true) then {s with pc := s.pc+8} else {s with pc := s.pc+4}

theorem op35000040_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W32 true (.gpr 0) 8) s = op35000040 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op35000040]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opaa1403e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 20), pc := s.pc+4}

theorem opaa1403e0_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) s = opaa1403e0 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opaa1403e0]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opa8c67bfd (s : State) : State :=
  {s with sp := s.sp+96, regs := (s.regs.write 29 (s.mem.read64 (s.sp))).write 30 (s.mem.read64 (s.sp+8)), pc := s.pc+4}

theorem opa8c67bfd_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp) 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 96)) s = opa8c67bfd s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0 h1 h2
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opa8c67bfd,h0,h1,h2]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op90000070 (s : State) : State :=
  {s with regs := s.regs.write 16 ((s.pc &&& 0xfffffffffffff000#64)+49152), pc := s.pc+4}

theorem op90000070_eq (pr : Program) (s : State) :
    pr.evalInst (.adr true (.gpr 16) 49152) s = op90000070 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op90000070]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opf9403610 (s : State) : State :=
  {s with regs := s.regs.write 16 (s.mem.read64 (reg s 16+104)), pc := s.pc+4}

theorem opf9403610_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 16+104) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 104)) s = opf9403610 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf9403610,h0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opd61f0200 (s : State) : State :=
  {s with pc := reg s 16}

theorem opd61f0200_eq (pr : Program) (s : State) :
    pr.evalInst (.br (.gpr 16)) s = opd61f0200 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd61f0200]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opf9403210 (s : State) : State :=
  {s with regs := s.regs.write 16 (s.mem.read64 (reg s 16+96)), pc := s.pc+4}

theorem opf9403210_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 16+96) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 96)) s = opf9403210 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf9403210,h0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op91000260 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 19 + 0), pc := s.pc+4}

theorem op91000260_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) (.gpr 19) 0 false) s = op91000260 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op91000260]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op97fffea6 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-1384)}

theorem op97fffea6_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-1384)) s = op97fffea6 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op97fffea6]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def op910183e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.sp + 96), pc := s.pc+4}

theorem op910183e0_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) s = op910183e0 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op910183e0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op940002b6 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+2776}

theorem op940002b6_eq (pr : Program) (s : State) :
    pr.evalInst (.bl 2776) s = op940002b6 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op940002b6]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opd290000a (s : State) : State :=
  {s with regs := s.regs.write 10 (32768), pc := s.pc+4}

theorem opd290000a_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 10) 32768 0) s = opd290000a s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd290000a]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opf2baa7ca (s : State) : State :=
  {s with regs := s.regs.write 10 ((reg s 10 &&& ~~~(65535#64 <<< 16)) ||| (54590#64 <<< 16)), pc := s.pc+4}

theorem opf2baa7ca_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 10) 54590 16) s = opf2baa7ca s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf2baa7ca]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opf2d63bca (s : State) : State :=
  {s with regs := s.regs.write 10 ((reg s 10 &&& ~~~(65535#64 <<< 32)) ||| (45534#64 <<< 32)), pc := s.pc+4}

theorem opf2d63bca_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 10) 45534 32) s = opf2d63bca s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf2d63bca]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opf2e033aa (s : State) : State :=
  {s with regs := s.regs.write 10 ((reg s 10 &&& ~~~(65535#64 <<< 48)) ||| (413#64 <<< 48)), pc := s.pc+4}

theorem opf2e033aa_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 10) 413 48) s = opf2e033aa s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf2e033aa]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opcb0a0129 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 9 - reg s 10), pc := s.pc+4}

theorem opcb0a0129_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) s = opcb0a0129 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opcb0a0129]
  all_goals try rfl
  all_goals simp only [BitVec.neg_eq_not_add]; congr 1; ac_rfl

def opd292d00a (s : State) : State :=
  {s with regs := s.regs.write 10 (38528), pc := s.pc+4}

theorem opd292d00a_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 10) 38528 0) s = opd292d00a s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd292d00a]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opf2a0130a (s : State) : State :=
  {s with regs := s.regs.write 10 ((reg s 10 &&& ~~~(65535#64 <<< 16)) ||| (152#64 <<< 16)), pc := s.pc+4}

theorem opf2a0130a_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 10) 152 16) s = opf2a0130a s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf2a0130a]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def op9aca0929 (s : State) : State :=
  {s with regs := s.regs.write 9 (if reg s 10 == 0 then 0 else reg s 9 / reg s 10), pc := s.pc+4}

theorem op9aca0929_eq (pr : Program) (s : State) :
    pr.evalInst (.dataProc2 .W64 .UDIV (.gpr 9) (.gpr 9) (.gpr 10)) s = op9aca0929 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op9aca0929]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def op91004261 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 19 + 16), pc := s.pc+4}

theorem op91004261_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 19) 16 false) s = op91004261 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op91004261]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op52800402 (s : State) : State :=
  {s with regs := s.regs.write 2 (32), pc := s.pc+4}

theorem op52800402_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W32 .MOVZ (.gpr 2) 32 0) s = op52800402 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op52800402]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def op52800043 (s : State) : State :=
  {s with regs := s.regs.write 3 (2), pc := s.pc+4}

theorem op52800043_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W32 .MOVZ (.gpr 3) 2 0) s = op52800043 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op52800043]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def op940002aa (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+2728}

theorem op940002aa_eq (pr : Program) (s : State) :
    pr.evalInst (.bl 2728) s = op940002aa s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op940002aa]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opb0000010 (s : State) : State :=
  {s with regs := s.regs.write 16 ((s.pc &&& 0xfffffffffffff000#64)+4096), pc := s.pc+4}

theorem opb0000010_eq (pr : Program) (s : State) :
    pr.evalInst (.adr true (.gpr 16) 4096) s = opb0000010 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opb0000010]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opf945da10 (s : State) : State :=
  {s with regs := s.regs.write 16 (s.mem.read64 (reg s 16+2992)), pc := s.pc+4}

theorem opf945da10_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 16+2992) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 2992)) s = opf945da10 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf945da10,h0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opf9462e10 (s : State) : State :=
  {s with regs := s.regs.write 16 (s.mem.read64 (reg s 16+3160)), pc := s.pc+4}

theorem opf9462e10_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 16+3160) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3160)) s = opf9462e10 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf9462e10,h0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

end Quic.ShellTime.ARM64
