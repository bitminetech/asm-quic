import Proofs.QuicMessageHashARM64Decode

namespace Quic.MessageHash.ARM64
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

theorem dec0 : Arm64.decode words[0]! = some (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-112))) := by
  rw [show words[0]! = 0xa9b97bfd by decide +kernel]
  rfl

def op0 (s : State) : State :=
  {s with sp := s.sp-112, mem := (s.mem.write64 (s.sp-112) (reg s 29)).write64 (s.sp-112+8) (reg s 30), pc := s.pc+4}

theorem op0_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp-112) 8 = true)
    (h2 : s.mem.canWrite (s.sp-112+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-112))) s = op0 s := by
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

theorem dec7 : Arm64.decode words[7]! = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) := by
  rw [show words[7]! = 0xaa1403e0 by decide +kernel]
  rfl

def op7 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 20), pc := s.pc+4}

theorem op7_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) s = op7 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op7]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec8 : Arm64.decode words[8]! = some (.bl (-9280)) := by
  rw [show words[8]! = 0x97fff6f0 by decide +kernel]
  rfl

def op8 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-9280)}

theorem op8_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-9280)) s = op8 s := by
  evaluateScalar op8
  all_goals try rfl

theorem dec9 : Arm64.decode words[9]! = some (.moveWide .W32 .MOVZ (.gpr 9) 254 0) := by
  rw [show words[9]! = 0x52801fc9 by decide +kernel]
  rfl

def op9 (s : State) : State :=
  {s with regs := s.regs.write 9 254, pc := s.pc+4}

theorem op9_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W32 .MOVZ (.gpr 9) 254 0) s = op9 s := by
  evaluateScalar op9
  all_goals try rfl

theorem dec10 : Arm64.decode words[10]! = some (.str .B8 (.gpr 9) (.Offset (.gpr 20) 728)) := by
  rw [show words[10]! = 0x390b6289 by decide +kernel]
  rfl

def op10 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 20+728) ((reg s 9).setWidth 8), pc := s.pc+4}

theorem op10_eq (pr : Program) (s : State)
    (h : s.mem.canWrite (reg s 20+728) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 9) (.Offset (.gpr 20) 728)) s = op10 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h
  evaluateScalar op10
  all_goals try rfl

theorem dec11 : Arm64.decode words[11]! = some (.addSubImm .W64 .ADD (.gpr 9) (.gpr 20) 728 false) := by
  rw [show words[11]! = 0x910b6289 by decide +kernel]
  rfl

def op11 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 20+728), pc := s.pc+4}

theorem op11_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 9) (.gpr 20) 728 false) s = op11 s := by
  evaluateScalar op11
  rw [BitVec.add_comm]

theorem dec12 : Arm64.decode words[12]! = some (.str .B8 .xzr (.Offset (.gpr 9) 1)) := by
  rw [show words[12]! = 0x3900053f by decide +kernel]
  rfl

def op12 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 9+1) 0, pc := s.pc+4}

theorem op12_eq (pr : Program) (s : State)
    (h : s.mem.canWrite (reg s 9+1) 1 = true) :
    pr.evalInst (.str .B8 .xzr (.Offset (.gpr 9) 1)) s = op12 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h
  evaluateScalar op12
  all_goals try rfl

theorem dec13 : Arm64.decode words[13]! = some (.str .B8 .xzr (.Offset (.gpr 9) 2)) := by
  rw [show words[13]! = 0x3900093f by decide +kernel]
  rfl

def op13 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 9+2) 0, pc := s.pc+4}

theorem op13_eq (pr : Program) (s : State)
    (h : s.mem.canWrite (reg s 9+2) 1 = true) :
    pr.evalInst (.str .B8 .xzr (.Offset (.gpr 9) 2)) s = op13 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h
  evaluateScalar op13
  all_goals try rfl

theorem dec14 : Arm64.decode words[14]! = some (.moveWide .W32 .MOVZ (.gpr 9) 32 0) := by
  rw [show words[14]! = 0x52800409 by decide +kernel]
  rfl

def op14 (s : State) : State :=
  {s with regs := s.regs.write 9 (32), pc := s.pc+4}

theorem op14_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W32 .MOVZ (.gpr 9) 32 0) s = op14 s := by
  simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, op14]
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec15 : Arm64.decode words[15]! = some (.str .B8 (.gpr 9) (.Offset (.gpr 20) 731)) := by
  rw [show words[15]! = 0x390b6e89 by decide +kernel]
  rfl

def op15 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 20+731) ((reg s 9).setWidth 8), pc := s.pc+4}

theorem op15_eq (pr : Program) (s : State)
    (h : s.mem.canWrite (reg s 20+731) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 9) (.Offset (.gpr 20) 731)) s = op15 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h
  evaluateScalar op15
  all_goals try rfl

theorem dec16 : Arm64.decode words[16]! = some (.addSubImm .W64 .ADD (.gpr 0) (.gpr 20) 732 false) := by
  rw [show words[16]! = 0x910b7280 by decide +kernel]
  rfl

def op16 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 20+732), pc := s.pc+4}

theorem op16_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) (.gpr 20) 732 false) s = op16 s := by
  evaluateScalar op16
  rw [BitVec.add_comm]

theorem dec17 : Arm64.decode words[17]! = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 20) 616 false) := by
  rw [show words[17]! = 0x9109a281 by decide +kernel]
  rfl

def op17 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 20+616), pc := s.pc+4}

theorem op17_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 20) 616 false) s = op17 s := by
  evaluateScalar op17
  rw [BitVec.add_comm]

theorem dec18 : Arm64.decode words[18]! = some (.moveWide .W64 .MOVZ (.gpr 2) 32 0) := by
  rw [show words[18]! = 0xd2800402 by decide +kernel]
  rfl

def op18 (s : State) : State :=
  {s with regs := s.regs.write 2 32, pc := s.pc+4}

theorem op18_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 2) 32 0) s = op18 s := by
  evaluateScalar op18
  all_goals try rfl

theorem dec19 : Arm64.decode words[19]! = some (.str .X64 (.gpr 2) (.Offset .sp 96)) := by
  rw [show words[19]! = 0xf90033e2 by decide +kernel]
  rfl

def op19 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+96) (reg s 2), pc := s.pc+4}

theorem op19_eq (pr : Program) (s : State)
    (align : s.spAligned = true)
    (h : s.mem.canWrite (s.sp+96) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 2) (.Offset .sp 96)) s = op19 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h
  evaluateScalar op19
  all_goals try rfl

theorem dec20 : Arm64.decode words[20]! = some (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) := by
  rw [show words[20]! = 0x8b020002 by decide +kernel]
  rfl

def op20 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0+reg s 2), pc := s.pc+4}

theorem op20_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) s = op20 s := by
  evaluateScalar op20
  rw [BitVec.add_comm]

theorem dec21 : Arm64.decode words[21]! = some (.str .X64 (.gpr 2) (.Offset .sp 104)) := by
  rw [show words[21]! = 0xf90037e2 by decide +kernel]
  rfl

def op21 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+104) (reg s 2), pc := s.pc+4}

theorem op21_eq (pr : Program) (s : State)
    (align : s.spAligned = true)
    (h : s.mem.canWrite (s.sp+104) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 2) (.Offset .sp 104)) s = op21 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h
  evaluateScalar op21
  all_goals try rfl

theorem dec22 : Arm64.decode words[22]! = some (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) := by
  rw [show words[22]! = 0xaa010002 by decide +kernel]
  rfl

def op22 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0 ||| reg s 1), pc := s.pc+4}

theorem op22_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) s = op22 s := by
  evaluateScalar op22
  all_goals try rfl

theorem dec23 : Arm64.decode words[23]! = some (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) := by
  rw [show words[23]! = 0xf240085f by decide +kernel]
  rfl

def op23 (s : State) : State :=
  {s with pstate := {n := (reg s 2 &&& 7#64).msb, z := ((reg s 2 &&& 7#64) == 0), c := false, v := false}, pc := s.pc+4}

theorem op23_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) s = op23 s := by
  evaluateScalar op23
  all_goals try rfl

theorem dec24 : Arm64.decode words[24]! = some (.bCond .NE 20) := by
  rw [show words[24]! = 0x540000a1 by decide +kernel]
  rfl

def op24 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op24_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 20) s = op24 s := by
  evaluateScalar op24
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec29 : Arm64.decode words[29]! = some (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 96)) := by
  rw [show words[29]! = 0xf94033e2 by decide +kernel]
  rfl

def op29 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.mem.read64 (s.sp+96)), pc := s.pc+4}

theorem op29_eq (pr : Program) (s : State)
    (align : s.spAligned = true)
    (h : s.mem.canRead (s.sp+96) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 96)) s = op29 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h
  evaluateScalar op29
  all_goals try rfl

theorem dec30 : Arm64.decode words[30]! = some (.addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false) := by
  rw [show words[30]! = 0xf100205f by decide +kernel]
  rfl

def op30 (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 2) (~~~8#64) true).2, pc := s.pc+4}

theorem op30_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false) s = op30 s := by
  evaluateScalar op30
  all_goals try rfl

theorem dec31 : Arm64.decode words[31]! = some (.bCond .CC 20) := by
  rw [show words[31]! = 0x540000a3 by decide +kernel]
  rfl

def op31 (s : State) : State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op31_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CC 20) s = op31 s := by
  evaluateScalar op31
  all_goals try rfl

theorem dec32 : Arm64.decode words[32]! = some (.ldr .W64 .X64 false (.gpr 3) (.PostIndex (.gpr 1) 8)) := by
  rw [show words[32]! = 0xf8408423 by decide +kernel]
  rfl

def op32 (s : State) : State :=
  {s with regs := (s.regs.write 1 (reg s 1+8)).write 3 (s.mem.read64 (reg s 1)), pc := s.pc+4}

theorem op32_eq (pr : Program) (s : State)
    (h : s.mem.canRead (reg s 1) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 3) (.PostIndex (.gpr 1) 8)) s = op32 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h
  evaluateScalar op32
  all_goals try rfl

theorem dec33 : Arm64.decode words[33]! = some (.str .X64 (.gpr 3) (.PostIndex (.gpr 0) 8)) := by
  rw [show words[33]! = 0xf8008403 by decide +kernel]
  rfl

def op33 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 0+8), mem := s.mem.write64 (reg s 0) (reg s 3), pc := s.pc+4}

theorem op33_eq (pr : Program) (s : State)
    (h : s.mem.canWrite (reg s 0) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 3) (.PostIndex (.gpr 0) 8)) s = op33 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h
  evaluateScalar op33
  all_goals try rfl

theorem dec34 : Arm64.decode words[34]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false) := by
  rw [show words[34]! = 0xd1002042 by decide +kernel]
  rfl

def op34 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 2-8), pc := s.pc+4}

theorem op34_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false) s = op34 s := by
  evaluateScalar op34
  rw [← BitVec.add_assoc,BitVec.add_comm (1#64 + 18446744073709551607#64)]
  rfl

theorem dec35 : Arm64.decode words[35]! = some (.b (-20)) := by
  rw [show words[35]! = 0x17fffffb by decide +kernel]
  rfl

def op35 (s : State) : State :=
  {s with pc := s.pc+(-20)}

theorem op35_eq (pr : Program) (s : State) :
    pr.evalInst (.b (-20)) s = op35 s := by
  evaluateScalar op35
  all_goals try rfl

theorem dec36 : Arm64.decode words[36]! = some (.cbz .W64 false (.gpr 2) 20) := by
  rw [show words[36]! = 0xb40000a2 by decide +kernel]
  rfl

def op36 (s : State) : State :=
  if (reg s 2 == 0#64) then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op36_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 2) 20) s = op36 s := by
  evaluateScalar op36
  all_goals try rfl

theorem dec41 : Arm64.decode words[41]! = some (.moveWide .W64 .MOVZ (.gpr 9) 36 0) := by
  rw [show words[41]! = 0xd2800489 by decide +kernel]
  rfl

def op41 (s : State) : State :=
  {s with regs := s.regs.write 9 36, pc := s.pc+4}

theorem op41_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 36 0) s = op41 s := by
  evaluateScalar op41
  all_goals try rfl

theorem dec42 : Arm64.decode words[42]! = some (.str .X64 (.gpr 9) (.Offset (.gpr 20) 720)) := by
  rw [show words[42]! = 0xf9016a89 by decide +kernel]
  rfl

def op42 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 20+720) (reg s 9), pc := s.pc+4}

theorem op42_eq (pr : Program) (s : State)
    (h : s.mem.canWrite (reg s 20+720) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 20) 720)) s = op42 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h
  evaluateScalar op42
  all_goals try rfl

theorem dec43 : Arm64.decode words[43]! = some (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) := by
  rw [show words[43]! = 0xa94573fb by decide +kernel]
  rfl

def op43 (s : State) : State :=
  {s with regs := (s.regs.write 27 (s.mem.read64 (s.sp+80))).write 28 (s.mem.read64 (s.sp+80+8)), pc := s.pc+4}

theorem op43_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+80) 8 = true)
    (h2 : s.mem.canRead (s.sp+80+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) s = op43 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op43
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec44 : Arm64.decode words[44]! = some (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) := by
  rw [show words[44]! = 0xa9446bf9 by decide +kernel]
  rfl

def op44 (s : State) : State :=
  {s with regs := (s.regs.write 25 (s.mem.read64 (s.sp+64))).write 26 (s.mem.read64 (s.sp+64+8)), pc := s.pc+4}

theorem op44_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+64) 8 = true)
    (h2 : s.mem.canRead (s.sp+64+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) s = op44 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op44
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec45 : Arm64.decode words[45]! = some (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) := by
  rw [show words[45]! = 0xa94363f7 by decide +kernel]
  rfl

def op45 (s : State) : State :=
  {s with regs := (s.regs.write 23 (s.mem.read64 (s.sp+48))).write 24 (s.mem.read64 (s.sp+48+8)), pc := s.pc+4}

theorem op45_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+48) 8 = true)
    (h2 : s.mem.canRead (s.sp+48+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) s = op45 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op45
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec46 : Arm64.decode words[46]! = some (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) := by
  rw [show words[46]! = 0xa9425bf5 by decide +kernel]
  rfl

def op46 (s : State) : State :=
  {s with regs := (s.regs.write 21 (s.mem.read64 (s.sp+32))).write 22 (s.mem.read64 (s.sp+32+8)), pc := s.pc+4}

theorem op46_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true)
    (h2 : s.mem.canRead (s.sp+32+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) s = op46 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op46
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec47 : Arm64.decode words[47]! = some (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) := by
  rw [show words[47]! = 0xa94153f3 by decide +kernel]
  rfl

def op47 (s : State) : State :=
  {s with regs := (s.regs.write 19 (s.mem.read64 (s.sp+16))).write 20 (s.mem.read64 (s.sp+16+8)), pc := s.pc+4}

theorem op47_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true)
    (h2 : s.mem.canRead (s.sp+16+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) s = op47 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op47
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

theorem dec48 : Arm64.decode words[48]! = some (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 112)) := by
  rw [show words[48]! = 0xa8c77bfd by decide +kernel]
  rfl

def op48 (s : State) : State :=
  {s with sp := s.sp+112, regs := (s.regs.write 29 (s.mem.read64 (s.sp))).write 30 (s.mem.read64 (s.sp+8)), pc := s.pc+4}

theorem op48_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp) 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 112)) s = op48 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op48
  all_goals try rfl

theorem dec49 : Arm64.decode words[49]! = some (.ret (.gpr 30)) := by
  rw [show words[49]! = 0xd65f03c0 by decide +kernel]
  rfl

def op49 (s : State) : State :=
  {s with pc := reg s 30}

theorem op49_eq (pr : Program) (s : State) :
    pr.evalInst (.ret (.gpr 30)) s = op49 s := by
  evaluateScalar op49
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

end Quic.MessageHash.ARM64
