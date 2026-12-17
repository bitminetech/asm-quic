import Proofs.QuicShellCloseARM64Fetch

namespace Quic.ShellClose.ARM64
open Quic.Baseline
open Arm64

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

def opa9ba7bfd (s : State) : State :=
  {s with sp := s.sp-96, mem := (s.mem.write64 (s.sp-96) (reg s 29)).write64 (s.sp-96+8) (reg s 30), pc := s.pc+4}

theorem opa9ba7bfd_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp-96) 8 = true)
    (h2 : s.mem.canWrite (s.sp-96+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-96))) s = opa9ba7bfd s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0 h1 h2
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opa9ba7bfd,h0,h1,h2]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op910003fd (s : State) : State :=
  {s with regs := s.regs.write 29 (s.sp), pc := s.pc+4}

theorem op910003fd_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) s = op910003fd s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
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
    execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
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
    execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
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
    execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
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
    execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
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
    execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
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
      execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opaa0003f3]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opf9400674 (s : State) : State :=
  {s with regs := s.regs.write 20 (s.mem.read64 (reg s 19+8)), pc := s.pc+4}

theorem opf9400674_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+8) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 19) 8)) s = opf9400674 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf9400674,h0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op91004275 (s : State) : State :=
  {s with regs := s.regs.write 21 (reg s 19+16), pc := s.pc+4}

theorem op91004275_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 21) (.gpr 19) 16 false) s = op91004275 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op91004275]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opb4000114 (s : State) : State :=
  if (reg s 20 == 0#64) then {s with pc := s.pc+(32)} else {s with pc := s.pc+4}

theorem opb4000114_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 20) 32) s = opb4000114 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opb4000114]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opf94002a0 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (reg s 21)), pc := s.pc+4}

theorem opf94002a0_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 21) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 21) 0)) s = opf94002a0 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf94002a0,h0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opd2800728 (s : State) : State :=
  {s with regs := s.regs.write 8 (57), pc := s.pc+4}

theorem opd2800728_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 8) 57 0) s = opd2800728 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd2800728]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opf90006a0 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 21+8) (reg s 0), pc := s.pc+4}

theorem opf90006a0_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 21+8) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 0) (.Offset (.gpr 21) 8)) s = opf90006a0 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf90006a0,h0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def op9100a2b5 (s : State) : State :=
  {s with regs := s.regs.write 21 (reg s 21+40), pc := s.pc+4}

theorem op9100a2b5_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 21) (.gpr 21) 40 false) s = op9100a2b5 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op9100a2b5]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opd1000694 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 20-1), pc := s.pc+4}

theorem opd1000694_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB (.gpr 20) (.gpr 20) 1 false) s = opd1000694 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd1000694]
  rw [← BitVec.add_assoc,BitVec.add_comm];rfl

def opb5ffff54 (s : State) : State :=
  if ((reg s 20 == 0#64) != true) then {s with pc := s.pc+(-24)} else {s with pc := s.pc+4}

theorem opb5ffff54_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 true (.gpr 20) (-24)) s = opb5ffff54 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opb5ffff54]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opf900067f (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 19+8) (0), pc := s.pc+4}

theorem opf900067f_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 19+8) 8 = true) :
    pr.evalInst (.str .X64 .xzr (.Offset (.gpr 19) 8)) s = opf900067f s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf900067f,h0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opd2800000 (s : State) : State :=
  {s with regs := s.regs.write 0 (0), pc := s.pc+4}

theorem opd2800000_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) s = opd2800000 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd2800000]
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
    execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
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
    execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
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
    execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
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
    execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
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
    execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opa94153f3,h0,h1,h2]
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
    execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opa8c67bfd,h0,h1,h2]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opd65f03c0 (s : State) : State :=
  {s with pc := reg s 30}

theorem opd65f03c0_eq (pr : Program) (s : State) :
    pr.evalInst (.ret (.gpr 30)) s = opd65f03c0 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd65f03c0]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opb40000f4 (s : State) : State :=
  if (reg s 20 == 0#64) then {s with pc := s.pc+(28)} else {s with pc := s.pc+4}

theorem opb40000f4_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 20) 28) s = opb40000f4 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opb40000f4]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def op94001fd9 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+32612}

theorem op94001fd9_eq (pr : Program) (s : State) :
    pr.evalInst (.bl 32612) s = op94001fd9 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op94001fd9]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opb9000aa0 (s : State) : State :=
  {s with mem := s.mem.write32 (reg s 21+8) ((reg s 0).setWidth 32), pc := s.pc+4}

theorem opb9000aa0_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 21+8) 4 = true) :
    pr.evalInst (.str .W32 (.gpr 0) (.Offset (.gpr 21) 8)) s = opb9000aa0 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opb9000aa0,h0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opb5ffff74 (s : State) : State :=
  if ((reg s 20 == 0#64) != true) then {s with pc := s.pc+(-20)} else {s with pc := s.pc+4}

theorem opb5ffff74_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 true (.gpr 20) (-20)) s = opb5ffff74 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opb5ffff74]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def op90000070 (s : State) : State :=
  {s with regs := s.regs.write 16 ((s.pc &&& 0xfffffffffffff000#64)+49152), pc := s.pc+4}

theorem op90000070_eq (pr : Program) (s : State) :
    pr.evalInst (.adr true (.gpr 16) 49152) s = op90000070 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op90000070]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opf9402e10 (s : State) : State :=
  {s with regs := s.regs.write 16 (s.mem.read64 (reg s 16+88)), pc := s.pc+4}

theorem opf9402e10_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 16+88) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 88)) s = opf9402e10 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf9402e10,h0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opd61f0200 (s : State) : State :=
  {s with pc := reg s 16}

theorem opd61f0200_eq (pr : Program) (s : State) :
    pr.evalInst (.br (.gpr 16)) s = opd61f0200 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opd61f0200]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opb4000134 (s : State) : State :=
  if (reg s 20 == 0#64) then {s with pc := s.pc+(36)} else {s with pc := s.pc+4}

theorem opb4000134_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 20) 36) s = opb4000134 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opb4000134]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def op9400027f (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+2556}

theorem op9400027f_eq (pr : Program) (s : State) :
    pr.evalInst (.bl 2556) s = op9400027f s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op9400027f]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def op94000280 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+2560}

theorem op94000280_eq (pr : Program) (s : State) :
    pr.evalInst (.bl 2560) s = op94000280 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op94000280]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opb9000ea0 (s : State) : State :=
  {s with mem := s.mem.write32 (reg s 21+12) ((reg s 0).setWidth 32), pc := s.pc+4}

theorem opb9000ea0_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 21+12) 4 = true) :
    pr.evalInst (.str .W32 (.gpr 0) (.Offset (.gpr 21) 12)) s = opb9000ea0 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opb9000ea0,h0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opb5ffff34 (s : State) : State :=
  if ((reg s 20 == 0#64) != true) then {s with pc := s.pc+(-28)} else {s with pc := s.pc+4}

theorem opb5ffff34_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 true (.gpr 20) (-28)) s = opb5ffff34 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opb5ffff34]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opb0000010 (s : State) : State :=
  {s with regs := s.regs.write 16 ((s.pc &&& 0xfffffffffffff000#64)+4096), pc := s.pc+4}

theorem opb0000010_eq (pr : Program) (s : State) :
    pr.evalInst (.adr true (.gpr 16) 4096) s = opb0000010 s := by
  first | rfl | skip
  all_goals
    simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
      execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
      Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
      BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opb0000010]
    all_goals try rfl
    all_goals try simp [BitVec.add_comm]

def opf9460e10 (s : State) : State :=
  {s with regs := s.regs.write 16 (s.mem.read64 (reg s 16+3096)), pc := s.pc+4}

theorem opf9460e10_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 16+3096) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3096)) s = opf9460e10 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf9460e10,h0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def opf945fa10 (s : State) : State :=
  {s with regs := s.regs.write 16 (s.mem.read64 (reg s 16+3056)), pc := s.pc+4}

theorem opf945fa10_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 16+3056) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3056)) s = opf945fa10 s := by
  try simp [reg,BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, opf945fa10,h0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

end Quic.ShellClose.ARM64
