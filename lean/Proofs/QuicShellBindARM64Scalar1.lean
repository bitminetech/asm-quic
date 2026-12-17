import Expected.QuicShellBindARM64Engine

namespace Quic.ShellUDP.Bind.ARM64.BindProof
open Quic.Baseline
open Arm64

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

def opd2800021 (s : State) : State :=
  {s with regs := s.regs.write 1 (1), pc := s.pc+4}

theorem opd2800021_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 1) 1 0) s = opd2800021 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd2800021]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd2800102 (s : State) : State :=
  {s with regs := s.regs.write 2 (8), pc := s.pc+4}

theorem opd2800102_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 2) 8 0) s = opd2800102 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd2800102]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd28000e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (7), pc := s.pc+4}

theorem opd28000e2_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 2) 7 0) s = opd28000e2 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd28000e2]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa1403e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 20), pc := s.pc+4}

theorem opaa1403e0_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) s = opaa1403e0 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opaa1403e0]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910183e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp + 96), pc := s.pc+4}

theorem op910183e1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) s = op910183e1 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op910183e1]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910203e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp + 128), pc := s.pc+4}

theorem op910203e2_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) s = op910203e2 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op910203e2]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffff77 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-548)}

theorem op97ffff77_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-548)) s = op97ffff77 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op97ffff77]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf94043e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.mem.read64 (s.sp+128)), pc := s.pc+4}

theorem opf94043e2_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+128) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 128)) s = opf94043e2 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0 h1
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf94043e2,h0,h1]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd2801908 (s : State) : State :=
  {s with regs := s.regs.write 8 (200), pc := s.pc+4}

theorem opd2801908_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 8) 200 0) s = opd2801908 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd2801908]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op54000362 (s : State) : State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+108} else {s with pc := s.pc+4}

theorem op54000362_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CS 108) s = op54000362 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op54000362]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd2800409 (s : State) : State :=
  {s with regs := s.regs.write 9 (32), pc := s.pc+4}

theorem opd2800409_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 32 0) s = opd2800409 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd2800409]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opb90083e9 (s : State) : State :=
  {s with mem := s.mem.write32 (s.sp+128) ((reg s 9).setWidth 32), pc := s.pc+4}

theorem opb90083e9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+128) 4 = true) :
    pr.evalInst (.str .W32 (.gpr 9) (.Offset .sp 128)) s = opb90083e9 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0 h1
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opb90083e9,h0,h1]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd2801988 (s : State) : State :=
  {s with regs := s.regs.write 8 (204), pc := s.pc+4}

theorem opd2801988_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 8) 204 0) s = opd2801988 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd2801988]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op54000242 (s : State) : State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+72} else {s with pc := s.pc+4}

theorem op54000242_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CS 72) s = op54000242 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op54000242]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd280050a (s : State) : State :=
  {s with regs := s.regs.write 10 (40), pc := s.pc+4}

theorem opd280050a_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 10) 40 0) s = opd280050a s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd280050a]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9b0a4d37 (s : State) : State :=
  {s with regs := s.regs.write 23 (reg s 19 + reg s 9 * reg s 10), pc := s.pc+4}

theorem op9b0a4d37_eq (pr : Program) (s : State) :
    pr.evalInst (.dataProc3 .W64 .MADD (.gpr 23) (.gpr 9) (.gpr 10) (.gpr 19)) s = op9b0a4d37 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op9b0a4d37]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910042f7 (s : State) : State :=
  {s with regs := s.regs.write 23 (reg s 23 + 16), pc := s.pc+4}

theorem op910042f7_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 23) (.gpr 23) 16 false) s = op910042f7 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op910042f7]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf90002f6 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 23+0) (reg s 22), pc := s.pc+4}

theorem opf90002f6_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 23+0) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 22) (.Offset (.gpr 23) 0)) s = opf90002f6 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf90002f6,h0]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910022e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 23 + 8), pc := s.pc+4}

theorem op910022e1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 8 false) s = op910022e1 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op910022e1]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910183e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.sp + 96), pc := s.pc+4}

theorem op910183e0_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) s = op910183e0 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op910183e0]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffff7b (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-532)}

theorem op97ffff7b_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-532)) s = op97ffff7b s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op97ffff7b]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op91000529 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 9 + 1), pc := s.pc+4}

theorem op91000529_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false) s = op91000529 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op91000529]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9000669 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 19+8) (reg s 9), pc := s.pc+4}

theorem opf9000669_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 19+8) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 19) 8)) s = opf9000669 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf9000669,h0]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910022a1 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 21 + 8), pc := s.pc+4}

theorem op910022a1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 21) 8 false) s = op910022a1 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op910022a1]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffff74 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-560)}

theorem op97ffff74_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-560)) s = op97ffff74 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op97ffff74]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd2800000 (s : State) : State :=
  {s with regs := s.regs.write 0 (0), pc := s.pc+4}

theorem opd2800000_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) s = opd2800000 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd2800000]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op14000007 (s : State) : State :=
  {s with pc := s.pc+28}

theorem op14000007_eq (pr : Program) (s : State) :
    pr.evalInst (.b 28) s = op14000007 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op14000007]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf90006b6 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 21+8) (reg s 22), pc := s.pc+4}

theorem opf90006b6_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 21+8) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 22) (.Offset (.gpr 21) 8)) s = opf90006b6 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf90006b6,h0]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd2800728 (s : State) : State :=
  {s with regs := s.regs.write 8 (57), pc := s.pc+4}

theorem opd2800728_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 8) 57 0) s = opd2800728 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd2800728]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9000aa0 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 21+16) (reg s 0), pc := s.pc+4}

theorem opf9000aa0_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 21+16) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 0) (.Offset (.gpr 21) 16)) s = opf9000aa0 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf9000aa0,h0]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa94573fb (s : State) : State :=
  {s with regs := (s.regs.write 27 (s.mem.read64 (s.sp+80))).write 28 (s.mem.read64 (s.sp+80+8)), pc := s.pc+4}

theorem opa94573fb_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+80) 8 = true)
    (h2 : s.mem.canRead (s.sp+80+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) s = opa94573fb s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0 h1 h2
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opa94573fb,h0,h1,h2]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa9446bf9 (s : State) : State :=
  {s with regs := (s.regs.write 25 (s.mem.read64 (s.sp+64))).write 26 (s.mem.read64 (s.sp+64+8)), pc := s.pc+4}

theorem opa9446bf9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+64) 8 = true)
    (h2 : s.mem.canRead (s.sp+64+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) s = opa9446bf9 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0 h1 h2
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opa9446bf9,h0,h1,h2]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa94363f7 (s : State) : State :=
  {s with regs := (s.regs.write 23 (s.mem.read64 (s.sp+48))).write 24 (s.mem.read64 (s.sp+48+8)), pc := s.pc+4}

theorem opa94363f7_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+48) 8 = true)
    (h2 : s.mem.canRead (s.sp+48+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) s = opa94363f7 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0 h1 h2
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opa94363f7,h0,h1,h2]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa9425bf5 (s : State) : State :=
  {s with regs := (s.regs.write 21 (s.mem.read64 (s.sp+32))).write 22 (s.mem.read64 (s.sp+32+8)), pc := s.pc+4}

theorem opa9425bf5_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true)
    (h2 : s.mem.canRead (s.sp+32+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) s = opa9425bf5 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0 h1 h2
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opa9425bf5,h0,h1,h2]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa94153f3 (s : State) : State :=
  {s with regs := (s.regs.write 19 (s.mem.read64 (s.sp+16))).write 20 (s.mem.read64 (s.sp+16+8)), pc := s.pc+4}

theorem opa94153f3_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true)
    (h2 : s.mem.canRead (s.sp+16+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) s = opa94153f3 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0 h1 h2
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opa94153f3,h0,h1,h2]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa8c97bfd (s : State) : State :=
  {s with sp := s.sp+144, regs := (s.regs.write 29 (s.mem.read64 (s.sp))).write 30 (s.mem.read64 (s.sp+8)), pc := s.pc+4}

theorem opa8c97bfd_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp) 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 144)) s = opa8c97bfd s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0 h1 h2
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opa8c97bfd,h0,h1,h2]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd65f03c0 (s : State) : State :=
  {s with pc := reg s 30}

theorem opd65f03c0_eq (pr : Program) (s : State) :
    pr.evalInst (.ret (.gpr 30)) s = opd65f03c0 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd65f03c0]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op54000ce2 (s : State) : State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+412} else {s with pc := s.pc+4}

theorem op54000ce2_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CS 412) s = op54000ce2 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op54000ce2]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op52800040 (s : State) : State :=
  {s with regs := s.regs.write 0 (2), pc := s.pc+4}

theorem op52800040_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W32 .MOVZ (.gpr 0) 2 0) s = op52800040 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op52800040]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op528003ca (s : State) : State :=
  {s with regs := s.regs.write 10 (30), pc := s.pc+4}

theorem op528003ca_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W32 .MOVZ (.gpr 10) 30 0) s = op528003ca s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op528003ca]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op1a800140 (s : State) : State :=
  {s with regs := s.regs.write 0 (if ConditionHolds .EQ s.pstate then ((reg s 10).setWidth 32).setWidth 64 else ((reg s 0).setWidth 32).setWidth 64), pc := s.pc+4}

theorem op1a800140_eq (pr : Program) (s : State) :
    pr.evalInst (.condSelect .W32 .CSEL (.gpr 0) (.gpr 10) (.gpr 0) .EQ) s = op1a800140 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op1a800140]
  all_goals try rfl
  all_goals split <;> simp [BitVec.and_assoc]
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op52800041 (s : State) : State :=
  {s with regs := s.regs.write 1 (2), pc := s.pc+4}

theorem op52800041_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W32 .MOVZ (.gpr 1) 2 0) s = op52800041 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op52800041]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op52800002 (s : State) : State :=
  {s with regs := s.regs.write 2 (0), pc := s.pc+4}

theorem op52800002_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W32 .MOVZ (.gpr 2) 0 0) s = op52800002 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op52800002]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

end Quic.ShellUDP.Bind.ARM64.BindProof
