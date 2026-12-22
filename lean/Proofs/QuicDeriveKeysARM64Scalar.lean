import Proofs.QuicDeriveKeysARM64Decode

namespace Quic.DeriveKeys.ARM64
open Quic.Baseline
open Arm64

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execLogicalImm,execBitfield,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,extendVal,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, *]))

private theorem leftComm (x y z : BitVec 64) : x + (y + z) = y + (x + z) := by ac_rfl

theorem dec0 : Arm64.decode words[0]! = some (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-96))) := by
  rw [show words[0]! = 0xa9ba7bfd by decide +kernel]
  rfl

def op0 (s : State) : State :=
  {s with sp := s.sp-96, mem := (s.mem.write64 (s.sp-96) (reg s 29)).write64 (s.sp-96+8) (reg s 30), pc := s.pc+4}

theorem op0_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp-96) 8 = true)
    (h2 : s.mem.canWrite (s.sp-96+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-96))) s = op0 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op0
  all_goals try rfl

theorem dec1 : Arm64.decode words[1]! = some (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) := by
  rw [show words[1]! = 0x910003fd by decide +kernel]
  rfl

def op1 (s : State) : State :=
  {s with regs := s.regs.write 29 (s.sp), pc := s.pc+4}

theorem op1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) s = op1 s := by
  evaluateScalar op1
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec2 : Arm64.decode words[2]! = some (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) := by
  rw [show words[2]! = 0xa90153f3 by decide +kernel]
  rfl

def op2 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+16) (reg s 19)).write64 (s.sp+16+8) (reg s 20), pc := s.pc+4}

theorem op2_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+16) 8 = true)
    (h2 : s.mem.canWrite (s.sp+16+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) s = op2 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op2
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec3 : Arm64.decode words[3]! = some (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) := by
  rw [show words[3]! = 0xa9025bf5 by decide +kernel]
  rfl

def op3 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+32) (reg s 21)).write64 (s.sp+32+8) (reg s 22), pc := s.pc+4}

theorem op3_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+32) 8 = true)
    (h2 : s.mem.canWrite (s.sp+32+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) s = op3 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op3
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec4 : Arm64.decode words[4]! = some (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) := by
  rw [show words[4]! = 0xa90363f7 by decide +kernel]
  rfl

def op4 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+48) (reg s 23)).write64 (s.sp+48+8) (reg s 24), pc := s.pc+4}

theorem op4_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+48) 8 = true)
    (h2 : s.mem.canWrite (s.sp+48+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) s = op4 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op4
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec5 : Arm64.decode words[5]! = some (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) := by
  rw [show words[5]! = 0xa9046bf9 by decide +kernel]
  rfl

def op5 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+64) (reg s 25)).write64 (s.sp+64+8) (reg s 26), pc := s.pc+4}

theorem op5_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+64) 8 = true)
    (h2 : s.mem.canWrite (s.sp+64+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) s = op5 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op5
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec6 : Arm64.decode words[6]! = some (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) := by
  rw [show words[6]! = 0xa90573fb by decide +kernel]
  rfl

def op6 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+80) (reg s 27)).write64 (s.sp+80+8) (reg s 28), pc := s.pc+4}

theorem op6_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+80) 8 = true)
    (h2 : s.mem.canWrite (s.sp+80+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) s = op6 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op6
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec7 : Arm64.decode words[7]! = some (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) := by
  rw [show words[7]! = 0xaa0003f3 by decide +kernel]
  rfl

def op7 (s : State) : State :=
  {s with regs := s.regs.write 19 (reg s 0), pc := s.pc+4}

theorem op7_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) s = op7 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op7]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec8 : Arm64.decode words[8]! = some (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0) := by
  rw [show words[8]! = 0xaa0103f4 by decide +kernel]
  rfl

def op8 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 1), pc := s.pc+4}

theorem op8_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0) s = op8 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op8]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec9 : Arm64.decode words[9]! = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0) := by
  rw [show words[9]! = 0xaa1303e0 by decide +kernel]
  rfl

def op9 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 19), pc := s.pc+4}

theorem op9_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0) s = op9 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op9]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec10 : Arm64.decode words[10]! = some (.adr false (.gpr 1) 4742) := by
  rw [show words[10]! = 0x50009421 by decide +kernel]
  rfl

def op10 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.pc+4742), pc := s.pc+4}

theorem op10_eq (pr : Program) (s : State) :
    pr.evalInst (.adr false (.gpr 1) 4742) s = op10 s := by
  evaluateScalar op10
  all_goals rw [BitVec.add_comm]

theorem dec11 : Arm64.decode words[11]! = some (.moveWide .W64 .MOVZ (.gpr 2) 8 0) := by
  rw [show words[11]! = 0xd2800102 by decide +kernel]
  rfl

def op11 (s : State) : State :=
  {s with regs := s.regs.write 2 (8), pc := s.pc+4}

theorem op11_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 2) 8 0) s = op11 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op11]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec12 : Arm64.decode words[12]! = some (.moveWide .W64 .MOVZ (.gpr 3) 0 0) := by
  rw [show words[12]! = 0xd2800003 by decide +kernel]
  rfl

def op12 (s : State) : State :=
  {s with regs := s.regs.write 3 (0), pc := s.pc+4}

theorem op12_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 3) 0 0) s = op12 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op12]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec13 : Arm64.decode words[13]! = some (.moveWide .W64 .MOVZ (.gpr 4) 0 0) := by
  rw [show words[13]! = 0xd2800004 by decide +kernel]
  rfl

def op13 (s : State) : State :=
  {s with regs := s.regs.write 4 (0), pc := s.pc+4}

theorem op13_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 4) 0 0) s = op13 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op13]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec14 : Arm64.decode words[14]! = some (.moveWide .W64 .MOVZ (.gpr 5) 16 0) := by
  rw [show words[14]! = 0xd2800205 by decide +kernel]
  rfl

def op14 (s : State) : State :=
  {s with regs := s.regs.write 5 (16), pc := s.pc+4}

theorem op14_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 5) 16 0) s = op14 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op14]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec15 : Arm64.decode words[15]! = some (.addSubImm .W64 .ADD (.gpr 6) (.gpr 20) 0 false) := by
  rw [show words[15]! = 0x91000286 by decide +kernel]
  rfl

def op15 (s : State) : State :=
  {s with regs := s.regs.write 6 (reg s 20+0), pc := s.pc+4}

theorem op15_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 6) (.gpr 20) 0 false) s = op15 s := by
  evaluateScalar op15
  all_goals rw [BitVec.add_comm]

theorem dec16 : Arm64.decode words[16]! = some (.bl (-640)) := by
  rw [show words[16]! = 0x97ffff60 by decide +kernel]
  rfl

def op16 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-640)}

theorem op16_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-640)) s = op16 s := by
  evaluateScalar op16
  all_goals try rfl

theorem dec17 : Arm64.decode words[17]! = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0) := by
  rw [show words[17]! = 0xaa1303e0 by decide +kernel]
  rfl

def op17 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 19), pc := s.pc+4}

theorem op17_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0) s = op17 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op17]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec18 : Arm64.decode words[18]! = some (.adr false (.gpr 1) 4718) := by
  rw [show words[18]! = 0x50009361 by decide +kernel]
  rfl

def op18 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.pc+4718), pc := s.pc+4}

theorem op18_eq (pr : Program) (s : State) :
    pr.evalInst (.adr false (.gpr 1) 4718) s = op18 s := by
  evaluateScalar op18
  all_goals rw [BitVec.add_comm]

theorem dec19 : Arm64.decode words[19]! = some (.moveWide .W64 .MOVZ (.gpr 2) 7 0) := by
  rw [show words[19]! = 0xd28000e2 by decide +kernel]
  rfl

def op19 (s : State) : State :=
  {s with regs := s.regs.write 2 (7), pc := s.pc+4}

theorem op19_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 2) 7 0) s = op19 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op19]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec20 : Arm64.decode words[20]! = some (.moveWide .W64 .MOVZ (.gpr 3) 0 0) := by
  rw [show words[20]! = 0xd2800003 by decide +kernel]
  rfl

def op20 (s : State) : State :=
  {s with regs := s.regs.write 3 (0), pc := s.pc+4}

theorem op20_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 3) 0 0) s = op20 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op20]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec21 : Arm64.decode words[21]! = some (.moveWide .W64 .MOVZ (.gpr 4) 0 0) := by
  rw [show words[21]! = 0xd2800004 by decide +kernel]
  rfl

def op21 (s : State) : State :=
  {s with regs := s.regs.write 4 (0), pc := s.pc+4}

theorem op21_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 4) 0 0) s = op21 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op21]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec22 : Arm64.decode words[22]! = some (.moveWide .W64 .MOVZ (.gpr 5) 12 0) := by
  rw [show words[22]! = 0xd2800185 by decide +kernel]
  rfl

def op22 (s : State) : State :=
  {s with regs := s.regs.write 5 (12), pc := s.pc+4}

theorem op22_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 5) 12 0) s = op22 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op22]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec23 : Arm64.decode words[23]! = some (.addSubImm .W64 .ADD (.gpr 6) (.gpr 20) 16 false) := by
  rw [show words[23]! = 0x91004286 by decide +kernel]
  rfl

def op23 (s : State) : State :=
  {s with regs := s.regs.write 6 (reg s 20+16), pc := s.pc+4}

theorem op23_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 6) (.gpr 20) 16 false) s = op23 s := by
  evaluateScalar op23
  all_goals rw [BitVec.add_comm]

theorem dec24 : Arm64.decode words[24]! = some (.bl (-672)) := by
  rw [show words[24]! = 0x97ffff58 by decide +kernel]
  rfl

def op24 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-672)}

theorem op24_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-672)) s = op24 s := by
  evaluateScalar op24
  all_goals try rfl

theorem dec25 : Arm64.decode words[25]! = some (.str .W32 .xzr (.Offset (.gpr 20) 28)) := by
  rw [show words[25]! = 0xb9001e9f by decide +kernel]
  rfl

def op25 (s : State) : State :=
  {s with mem := s.mem.write32 (reg s 20+28) 0, pc := s.pc+4}

theorem op25_eq (pr : Program) (s : State) (grant : s.mem.canWrite (reg s 20+28) 4 = true) :
    pr.evalInst (.str .W32 .xzr (.Offset (.gpr 20) 28)) s = op25 s := by
  simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64] at grant
  evaluateScalar op25
  all_goals rw [BitVec.add_comm]

theorem dec26 : Arm64.decode words[26]! = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0) := by
  rw [show words[26]! = 0xaa1303e0 by decide +kernel]
  rfl

def op26 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 19), pc := s.pc+4}

theorem op26_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0) s = op26 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op26]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec27 : Arm64.decode words[27]! = some (.adr false (.gpr 1) 4689) := by
  rw [show words[27]! = 0x30009281 by decide +kernel]
  rfl

def op27 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.pc+4689), pc := s.pc+4}

theorem op27_eq (pr : Program) (s : State) :
    pr.evalInst (.adr false (.gpr 1) 4689) s = op27 s := by
  evaluateScalar op27
  all_goals rw [BitVec.add_comm]

theorem dec28 : Arm64.decode words[28]! = some (.moveWide .W64 .MOVZ (.gpr 2) 7 0) := by
  rw [show words[28]! = 0xd28000e2 by decide +kernel]
  rfl

def op28 (s : State) : State :=
  {s with regs := s.regs.write 2 (7), pc := s.pc+4}

theorem op28_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 2) 7 0) s = op28 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op28]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec29 : Arm64.decode words[29]! = some (.moveWide .W64 .MOVZ (.gpr 3) 0 0) := by
  rw [show words[29]! = 0xd2800003 by decide +kernel]
  rfl

def op29 (s : State) : State :=
  {s with regs := s.regs.write 3 (0), pc := s.pc+4}

theorem op29_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 3) 0 0) s = op29 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op29]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec30 : Arm64.decode words[30]! = some (.moveWide .W64 .MOVZ (.gpr 4) 0 0) := by
  rw [show words[30]! = 0xd2800004 by decide +kernel]
  rfl

def op30 (s : State) : State :=
  {s with regs := s.regs.write 4 (0), pc := s.pc+4}

theorem op30_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 4) 0 0) s = op30 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op30]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec31 : Arm64.decode words[31]! = some (.moveWide .W64 .MOVZ (.gpr 5) 16 0) := by
  rw [show words[31]! = 0xd2800205 by decide +kernel]
  rfl

def op31 (s : State) : State :=
  {s with regs := s.regs.write 5 (16), pc := s.pc+4}

theorem op31_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 5) 16 0) s = op31 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op31]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec32 : Arm64.decode words[32]! = some (.addSubImm .W64 .ADD (.gpr 6) (.gpr 20) 32 false) := by
  rw [show words[32]! = 0x91008286 by decide +kernel]
  rfl

def op32 (s : State) : State :=
  {s with regs := s.regs.write 6 (reg s 20+32), pc := s.pc+4}

theorem op32_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 6) (.gpr 20) 32 false) s = op32 s := by
  evaluateScalar op32
  all_goals rw [BitVec.add_comm]

theorem dec33 : Arm64.decode words[33]! = some (.bl (-708)) := by
  rw [show words[33]! = 0x97ffff4f by decide +kernel]
  rfl

def op33 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-708)}

theorem op33_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-708)) s = op33 s := by
  evaluateScalar op33
  all_goals try rfl

theorem dec34 : Arm64.decode words[34]! = some (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) := by
  rw [show words[34]! = 0xa94573fb by decide +kernel]
  rfl

def op34 (s : State) : State :=
  {s with regs := (s.regs.write 27 (s.mem.read64 (s.sp+80))).write 28 (s.mem.read64 (s.sp+80+8)), pc := s.pc+4}

theorem op34_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+80) 8 = true)
    (h2 : s.mem.canRead (s.sp+80+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) s = op34 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op34
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec35 : Arm64.decode words[35]! = some (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) := by
  rw [show words[35]! = 0xa9446bf9 by decide +kernel]
  rfl

def op35 (s : State) : State :=
  {s with regs := (s.regs.write 25 (s.mem.read64 (s.sp+64))).write 26 (s.mem.read64 (s.sp+64+8)), pc := s.pc+4}

theorem op35_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+64) 8 = true)
    (h2 : s.mem.canRead (s.sp+64+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) s = op35 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op35
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec36 : Arm64.decode words[36]! = some (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) := by
  rw [show words[36]! = 0xa94363f7 by decide +kernel]
  rfl

def op36 (s : State) : State :=
  {s with regs := (s.regs.write 23 (s.mem.read64 (s.sp+48))).write 24 (s.mem.read64 (s.sp+48+8)), pc := s.pc+4}

theorem op36_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+48) 8 = true)
    (h2 : s.mem.canRead (s.sp+48+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) s = op36 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op36
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec37 : Arm64.decode words[37]! = some (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) := by
  rw [show words[37]! = 0xa9425bf5 by decide +kernel]
  rfl

def op37 (s : State) : State :=
  {s with regs := (s.regs.write 21 (s.mem.read64 (s.sp+32))).write 22 (s.mem.read64 (s.sp+32+8)), pc := s.pc+4}

theorem op37_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true)
    (h2 : s.mem.canRead (s.sp+32+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) s = op37 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op37
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec38 : Arm64.decode words[38]! = some (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) := by
  rw [show words[38]! = 0xa94153f3 by decide +kernel]
  rfl

def op38 (s : State) : State :=
  {s with regs := (s.regs.write 19 (s.mem.read64 (s.sp+16))).write 20 (s.mem.read64 (s.sp+16+8)), pc := s.pc+4}

theorem op38_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true)
    (h2 : s.mem.canRead (s.sp+16+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) s = op38 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op38
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec39 : Arm64.decode words[39]! = some (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 96)) := by
  rw [show words[39]! = 0xa8c67bfd by decide +kernel]
  rfl

def op39 (s : State) : State :=
  {s with sp := s.sp+96, regs := (s.regs.write 29 (s.mem.read64 (s.sp))).write 30 (s.mem.read64 (s.sp+8)), pc := s.pc+4}

theorem op39_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp) 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 96)) s = op39 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op39
  all_goals try rfl

theorem dec40 : Arm64.decode words[40]! = some (.ret (.gpr 30)) := by
  rw [show words[40]! = 0xd65f03c0 by decide +kernel]
  rfl

def op40 (s : State) : State :=
  {s with pc := reg s 30}

theorem op40_eq (pr : Program) (s : State) :
    pr.evalInst (.ret (.gpr 30)) s = op40 s := by
  evaluateScalar op40
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

end Quic.DeriveKeys.ARM64
