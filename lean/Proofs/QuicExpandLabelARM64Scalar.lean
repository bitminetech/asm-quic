import Expected.QuicExpandLabelARM64Program
namespace Quic.ExpandLabel.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}

set_option linter.unusedSimpArgs false


local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execLogicalImm,execBitfield,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,extendVal,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,Quic.HeapFree.ARM64.reg,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, *]))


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

def op1 (s : State) : State :=
  {s with regs := s.regs.write 29 (s.sp+0), pc := s.pc+4}

theorem op1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) s = op1 s := by
  evaluateScalar op1
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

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

def op7 (s : State) : State :=
  {s with sp := s.sp-464, pc := s.pc+4}

theorem op7_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB .sp .sp 464 false) s = op7 s := by
  evaluateScalar op7
  all_goals simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc] <;> simp [BitVec.add_comm]

def op8 (s : State) : State :=
  {s with regs := s.regs.write 19 (reg s 0), pc := s.pc+4}

theorem op8_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) s = op8 s := by
  evaluateScalar op8
  all_goals try rfl

def op9 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 1), pc := s.pc+4}

theorem op9_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0) s = op9 s := by
  evaluateScalar op9
  all_goals try rfl

def op10 (s : State) : State :=
  {s with regs := s.regs.write 21 (reg s 2), pc := s.pc+4}

theorem op10_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 2) .LSL 0) s = op10 s := by
  evaluateScalar op10
  all_goals try rfl

def op11 (s : State) : State :=
  {s with regs := s.regs.write 22 (reg s 3), pc := s.pc+4}

theorem op11_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 3) .LSL 0) s = op11 s := by
  evaluateScalar op11
  all_goals try rfl

def op12 (s : State) : State :=
  {s with regs := s.regs.write 23 (reg s 4), pc := s.pc+4}

theorem op12_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 23) .xzr (.gpr 4) .LSL 0) s = op12 s := by
  evaluateScalar op12
  all_goals try rfl

def op13 (s : State) : State :=
  {s with regs := s.regs.write 24 (reg s 5), pc := s.pc+4}

theorem op13_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 24) .xzr (.gpr 5) .LSL 0) s = op13 s := by
  evaluateScalar op13
  all_goals try rfl

def op14 (s : State) : State :=
  {s with regs := s.regs.write 25 (reg s 6), pc := s.pc+4}

theorem op14_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 25) .xzr (.gpr 6) .LSL 0) s = op14 s := by
  evaluateScalar op14
  all_goals try rfl

def op15 (s : State) : State :=
  {s with regs := s.regs.write 10 (32), pc := s.pc+4}

theorem op15_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 10) 32 0) s = op15 s := by
  evaluateScalar op15
  all_goals try rfl

def op16 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+16) ((reg s 10).setWidth 64), pc := s.pc+4}

theorem op16_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+16) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 10) (.Offset .sp 16)) s = op16 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op16
  all_goals try rfl

def op17 (s : State) : State :=
  {s with regs := s.regs.write 17 (56), pc := s.pc+4}

theorem op17_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 17) 56 0) s = op17 s := by
  evaluateScalar op17
  all_goals try rfl

def op18 (s : State) : State :=
  {s with regs := s.regs.write 17 ((reg s 17 &&& ~~~(65535#64 <<< 16))), pc := s.pc+4}

theorem op18_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 17) 0 16) s = op18 s := by
  evaluateScalar op18
  all_goals try rfl

def op19 (s : State) : State :=
  {s with regs := s.regs.write 17 ((reg s 17 &&& ~~~(65535#64 <<< 32))), pc := s.pc+4}

theorem op19_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 17) 0 32) s = op19 s := by
  evaluateScalar op19
  all_goals try rfl

def op20 (s : State) : State :=
  {s with regs := s.regs.write 17 ((reg s 17 &&& ~~~(65535#64 <<< 48))), pc := s.pc+4}

theorem op20_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 17) 0 48) s = op20 s := by
  evaluateScalar op20
  all_goals try rfl

def op21 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp) ((reg s 17).setWidth 64), pc := s.pc+4}

theorem op21_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 17) (.Offset .sp 0)) s = op21 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op21
  all_goals try rfl

def op22 (s : State) : State :=
  {s with regs := s.regs.write 17 (24), pc := s.pc+4}

theorem op22_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 17) 24 0) s = op22 s := by
  evaluateScalar op22
  all_goals try rfl

def op23 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+8) ((reg s 17).setWidth 64), pc := s.pc+4}

theorem op23_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+8) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 17) (.Offset .sp 8)) s = op23 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op23
  all_goals try rfl

def op24 (s : State) : State :=
  {s with regs := (s.regs.write 9 (s.mem.read64 (reg s 19))).write 10 (s.mem.read64 (reg s 19+8)), pc := s.pc+4}

theorem op24_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19) 8 = true)
    (h1 : s.mem.canRead (reg s 19+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset (.gpr 19) 0)) s = op24 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op24
  all_goals try rfl

def op25 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+24) (reg s 9)).write64 (s.sp+24+8) (reg s 10), pc := s.pc+4}

theorem op25_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+24) 8 = true)
    (h2 : s.mem.canWrite (s.sp+24+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 24)) s = op25 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op25
  all_goals try rfl

def op26 (s : State) : State :=
  {s with regs := (s.regs.write 9 (s.mem.read64 (reg s 19+16))).write 10 (s.mem.read64 (reg s 19+16+8)), pc := s.pc+4}

theorem op26_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+16) 8 = true)
    (h1 : s.mem.canRead (reg s 19+16+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset (.gpr 19) 16)) s = op26 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op26
  all_goals try rfl

def op27 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+40) (reg s 9)).write64 (s.sp+40+8) (reg s 10), pc := s.pc+4}

theorem op27_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+40) 8 = true)
    (h2 : s.mem.canWrite (s.sp+40+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 40)) s = op27 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op27
  all_goals try rfl

def op28 (s : State) : State :=
  {s with regs := s.regs.write 26 (s.sp+80), pc := s.pc+4}

theorem op28_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 26) .sp 80 false) s = op28 s := by
  evaluateScalar op28
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

def op29 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 24 >>> 8), pc := s.pc+4}

theorem op29_eq (pr : Program) (s : State) :
    pr.evalInst (.bitfield .W64 .UBFM (.gpr 9) (.gpr 24) 8 63) s = op29 s := by
  evaluateScalar op29
  all_goals try rfl

def op30 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 26) ((reg s 9).setWidth 8), pc := s.pc+4}

theorem op30_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 26) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 9) (.Offset (.gpr 26) 0)) s = op30 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op30
  all_goals try rfl

def op31 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 26+1) ((reg s 24).setWidth 8), pc := s.pc+4}

theorem op31_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 26+1) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 24) (.Offset (.gpr 26) 1)) s = op31 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op31
  all_goals try rfl

def op32 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 21+6), pc := s.pc+4}

theorem op32_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 9) (.gpr 21) 6 false) s = op32 s := by
  evaluateScalar op32
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

def op33 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 26+2) ((reg s 9).setWidth 8), pc := s.pc+4}

theorem op33_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 26+2) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 9) (.Offset (.gpr 26) 2)) s = op33 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op33
  all_goals try rfl

def op34 (s : State) : State :=
  {s with regs := s.regs.write 9 (27764), pc := s.pc+4}

theorem op34_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 27764 0) s = op34 s := by
  evaluateScalar op34
  all_goals try rfl

def op35 (s : State) : State :=
  {s with regs := s.regs.write 9 ((reg s 9 &&& ~~~(65535#64 <<< 16)) ||| (12659#64 <<< 16)), pc := s.pc+4}

theorem op35_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 9) 12659 16) s = op35 s := by
  evaluateScalar op35
  all_goals try rfl

def op36 (s : State) : State :=
  {s with regs := s.regs.write 9 ((reg s 9 &&& ~~~(65535#64 <<< 32)) ||| (8243#64 <<< 32)), pc := s.pc+4}

theorem op36_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 9) 8243 32) s = op36 s := by
  evaluateScalar op36
  all_goals try rfl

def op37 (s : State) : State :=
  {s with regs := s.regs.write 9 ((reg s 9 &&& ~~~(65535#64 <<< 48)) ||| (0#64 <<< 48)), pc := s.pc+4}

theorem op37_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 9) 0 48) s = op37 s := by
  evaluateScalar op37
  all_goals try rfl

def op38 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 26+3) ((reg s 9).setWidth 64), pc := s.pc+4}

theorem op38_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 26+3) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.UnscaledOffset (.gpr 26) 3)) s = op38 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op38
  all_goals try rfl

def op39 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 26+9), pc := s.pc+4}

theorem op39_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) (.gpr 26) 9 false) s = op39 s := by
  evaluateScalar op39
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

def op40 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 20), pc := s.pc+4}

theorem op40_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 20) .LSL 0) s = op40 s := by
  evaluateScalar op40
  all_goals try rfl

def op41 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 21), pc := s.pc+4}

theorem op41_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 21) .LSL 0) s = op41 s := by
  evaluateScalar op41
  all_goals try rfl

def op42 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+560) ((reg s 2).setWidth 64), pc := s.pc+4}

theorem op42_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+560) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 2) (.Offset .sp 560)) s = op42 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op42
  all_goals try rfl

def op43 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0+reg s 2), pc := s.pc+4}

theorem op43_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) s = op43 s := by
  evaluateScalar op43
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op44 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+568) ((reg s 2).setWidth 64), pc := s.pc+4}

theorem op44_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+568) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 2) (.Offset .sp 568)) s = op44 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op44
  all_goals try rfl

def op45 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0 ||| reg s 1), pc := s.pc+4}

theorem op45_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) s = op45 s := by
  evaluateScalar op45
  all_goals try rfl

def op46 (s : State) : State :=
  {s with pstate := {n := (reg s 2 &&& 7#64).msb, z := ((reg s 2 &&& 7#64) == 0), c := false, v := false}, pc := s.pc+4}

theorem op46_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) s = op46 s := by
  evaluateScalar op46
  all_goals try rfl

def op47 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op47_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 20) s = op47 s := by
  evaluateScalar op47
  all_goals try rfl

def op48 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp+560), pc := s.pc+4}

theorem op48_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 560 false) s = op48 s := by
  evaluateScalar op48
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

def op49 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-2724)}

theorem op49_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-2724)) s = op49 s := by
  evaluateScalar op49
  all_goals try rfl

def op50 (s : State) : State :=
  {s with regs := s.regs.write 0 ((s.mem.read64 (s.sp+568)).setWidth 64), pc := s.pc+4}

theorem op50_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+568) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 568)) s = op50 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op50
  all_goals try rfl

def op51 (s : State) : State :=
  {s with pc := s.pc+(52)}

theorem op51_eq (pr : Program) (s : State) :
    pr.evalInst (.b 52) s = op51 s := by
  evaluateScalar op51
  all_goals try rfl

def op52 (s : State) : State :=
  {s with regs := s.regs.write 2 ((s.mem.read64 (s.sp+560)).setWidth 64), pc := s.pc+4}

theorem op52_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+560) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 560)) s = op52 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op52
  all_goals try rfl

def op53 (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 2) (~~~8#64) true).2, pc := s.pc+4}

theorem op53_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false) s = op53 s := by
  evaluateScalar op53
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

def op54 (s : State) : State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op54_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CC 20) s = op54 s := by
  evaluateScalar op54
  all_goals try rfl

def op55 (s : State) : State :=
  {s with regs := (s.regs.write 1 (reg s 1+8)).write 3 ((s.mem.read64 (reg s 1)).setWidth 64), pc := s.pc+4}

theorem op55_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 1) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 3) (.PostIndex (.gpr 1) 8)) s = op55 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op55
  all_goals try rfl

def op56 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 0) ((reg s 3).setWidth 64), regs := s.regs.write 0 ((reg s 0+8)), pc := s.pc+4}

theorem op56_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 0) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 3) (.PostIndex (.gpr 0) 8)) s = op56 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op56
  all_goals try rfl

def op57 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 2-8), pc := s.pc+4}

theorem op57_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false) s = op57 s := by
  evaluateScalar op57
  all_goals simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc] <;> simp [BitVec.add_comm]

def op58 (s : State) : State :=
  {s with pc := s.pc+(-20)}

theorem op58_eq (pr : Program) (s : State) :
    pr.evalInst (.b (-20)) s = op58 s := by
  evaluateScalar op58
  all_goals try rfl

def op59 (s : State) : State :=
  if (reg s 2 == 0) then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op59_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 2) 20) s = op59 s := by
  evaluateScalar op59
  all_goals try rfl

def op60 (s : State) : State :=
  {s with regs := (s.regs.write 1 (reg s 1+1)).write 3 ((s.mem.read8 (reg s 1)).setWidth 64), pc := s.pc+4}

theorem op60_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 1) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1)) s = op60 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op60
  all_goals try rfl

def op61 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 0) ((reg s 3).setWidth 8), regs := s.regs.write 0 ((reg s 0+1)), pc := s.pc+4}

theorem op61_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 0) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1)) s = op61 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op61
  all_goals try rfl

def op62 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 2-1), pc := s.pc+4}

theorem op62_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 1 false) s = op62 s := by
  evaluateScalar op62
  all_goals simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc] <;> simp [BitVec.add_comm]

def op63 (s : State) : State :=
  {s with pc := s.pc+(-16)}

theorem op63_eq (pr : Program) (s : State) :
    pr.evalInst (.b (-16)) s = op63 s := by
  evaluateScalar op63
  all_goals try rfl

def op64 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 0) ((reg s 23).setWidth 8), regs := s.regs.write 0 ((reg s 0+1)), pc := s.pc+4}

theorem op64_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 0) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 23) (.PostIndex (.gpr 0) 1)) s = op64 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op64
  all_goals try rfl

def op65 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 22), pc := s.pc+4}

theorem op65_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 22) .LSL 0) s = op65 s := by
  evaluateScalar op65
  all_goals try rfl

def op66 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 23), pc := s.pc+4}

theorem op66_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 23) .LSL 0) s = op66 s := by
  evaluateScalar op66
  all_goals try rfl

def op67 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+560) ((reg s 2).setWidth 64), pc := s.pc+4}

theorem op67_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+560) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 2) (.Offset .sp 560)) s = op67 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op67
  all_goals try rfl

def op68 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0+reg s 2), pc := s.pc+4}

theorem op68_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) s = op68 s := by
  evaluateScalar op68
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op69 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+568) ((reg s 2).setWidth 64), pc := s.pc+4}

theorem op69_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+568) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 2) (.Offset .sp 568)) s = op69 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op69
  all_goals try rfl

def op70 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0 ||| reg s 1), pc := s.pc+4}

theorem op70_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) s = op70 s := by
  evaluateScalar op70
  all_goals try rfl

def op71 (s : State) : State :=
  {s with pstate := {n := (reg s 2 &&& 7#64).msb, z := ((reg s 2 &&& 7#64) == 0), c := false, v := false}, pc := s.pc+4}

theorem op71_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) s = op71 s := by
  evaluateScalar op71
  all_goals try rfl

def op72 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op72_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 20) s = op72 s := by
  evaluateScalar op72
  all_goals try rfl

def op73 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp+560), pc := s.pc+4}

theorem op73_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 560 false) s = op73 s := by
  evaluateScalar op73
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

def op74 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-2824)}

theorem op74_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-2824)) s = op74 s := by
  evaluateScalar op74
  all_goals try rfl

def op75 (s : State) : State :=
  {s with regs := s.regs.write 0 ((s.mem.read64 (s.sp+568)).setWidth 64), pc := s.pc+4}

theorem op75_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+568) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 568)) s = op75 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op75
  all_goals try rfl

def op76 (s : State) : State :=
  {s with pc := s.pc+(52)}

theorem op76_eq (pr : Program) (s : State) :
    pr.evalInst (.b 52) s = op76 s := by
  evaluateScalar op76
  all_goals try rfl

def op77 (s : State) : State :=
  {s with regs := s.regs.write 2 ((s.mem.read64 (s.sp+560)).setWidth 64), pc := s.pc+4}

theorem op77_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+560) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 560)) s = op77 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op77
  all_goals try rfl

def op78 (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 2) (~~~8#64) true).2, pc := s.pc+4}

theorem op78_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false) s = op78 s := by
  evaluateScalar op78
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

def op79 (s : State) : State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op79_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CC 20) s = op79 s := by
  evaluateScalar op79
  all_goals try rfl

def op80 (s : State) : State :=
  {s with regs := (s.regs.write 1 (reg s 1+8)).write 3 ((s.mem.read64 (reg s 1)).setWidth 64), pc := s.pc+4}

theorem op80_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 1) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 3) (.PostIndex (.gpr 1) 8)) s = op80 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op80
  all_goals try rfl

def op81 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 0) ((reg s 3).setWidth 64), regs := s.regs.write 0 ((reg s 0+8)), pc := s.pc+4}

theorem op81_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 0) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 3) (.PostIndex (.gpr 0) 8)) s = op81 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op81
  all_goals try rfl

def op82 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 2-8), pc := s.pc+4}

theorem op82_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false) s = op82 s := by
  evaluateScalar op82
  all_goals simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc] <;> simp [BitVec.add_comm]

def op83 (s : State) : State :=
  {s with pc := s.pc+(-20)}

theorem op83_eq (pr : Program) (s : State) :
    pr.evalInst (.b (-20)) s = op83 s := by
  evaluateScalar op83
  all_goals try rfl

def op84 (s : State) : State :=
  if (reg s 2 == 0) then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op84_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 2) 20) s = op84 s := by
  evaluateScalar op84
  all_goals try rfl

def op85 (s : State) : State :=
  {s with regs := (s.regs.write 1 (reg s 1+1)).write 3 ((s.mem.read8 (reg s 1)).setWidth 64), pc := s.pc+4}

theorem op85_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 1) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1)) s = op85 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op85
  all_goals try rfl

def op86 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 0) ((reg s 3).setWidth 8), regs := s.regs.write 0 ((reg s 0+1)), pc := s.pc+4}

theorem op86_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 0) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1)) s = op86 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op86
  all_goals try rfl

def op87 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 2-1), pc := s.pc+4}

theorem op87_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 1 false) s = op87 s := by
  evaluateScalar op87
  all_goals simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc] <;> simp [BitVec.add_comm]

def op88 (s : State) : State :=
  {s with pc := s.pc+(-16)}

theorem op88_eq (pr : Program) (s : State) :
    pr.evalInst (.b (-16)) s = op88 s := by
  evaluateScalar op88
  all_goals try rfl

def op89 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 0-reg s 26), pc := s.pc+4}

theorem op89_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 9) (.gpr 0) (.gpr 26) .LSL 0) s = op89 s := by
  evaluateScalar op89
  all_goals simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc] <;> simp [BitVec.add_comm]
  rw [← BitVec.add_assoc,BitVec.add_comm _ 1#64,BitVec.add_assoc]

def op90 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+72) ((reg s 9).setWidth 64), pc := s.pc+4}

theorem op90_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+72) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset .sp 72)) s = op90 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op90
  all_goals try rfl

def op91 (s : State) : State :=
  {s with regs := s.regs.write 17 (104), pc := s.pc+4}

theorem op91_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 17) 104 0) s = op91 s := by
  evaluateScalar op91
  all_goals try rfl

def op92 (s : State) : State :=
  {s with regs := s.regs.write 17 ((reg s 17 &&& ~~~(65535#64 <<< 16))), pc := s.pc+4}

theorem op92_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 17) 0 16) s = op92 s := by
  evaluateScalar op92
  all_goals try rfl

def op93 (s : State) : State :=
  {s with regs := s.regs.write 17 ((reg s 17 &&& ~~~(65535#64 <<< 32))), pc := s.pc+4}

theorem op93_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 17) 0 32) s = op93 s := by
  evaluateScalar op93
  all_goals try rfl

def op94 (s : State) : State :=
  {s with regs := s.regs.write 17 ((reg s 17 &&& ~~~(65535#64 <<< 48))), pc := s.pc+4}

theorem op94_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 17) 0 48) s = op94 s := by
  evaluateScalar op94
  all_goals try rfl

def op95 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+56) ((reg s 17).setWidth 64), pc := s.pc+4}

theorem op95_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+56) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 17) (.Offset .sp 56)) s = op95 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op95
  all_goals try rfl

def op96 (s : State) : State :=
  {s with regs := s.regs.write 17 (24), pc := s.pc+4}

theorem op96_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 17) 24 0) s = op96 s := by
  evaluateScalar op96
  all_goals try rfl

def op97 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+64) ((reg s 17).setWidth 64), pc := s.pc+4}

theorem op97_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+64) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 17) (.Offset .sp 64)) s = op97 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op97
  all_goals try rfl

def op98 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+160) ((reg s 24).setWidth 64), pc := s.pc+4}

theorem op98_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+160) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 24) (.Offset .sp 160)) s = op98 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op98
  all_goals try rfl

def op99 (s : State) : State :=
  {s with regs := s.regs.write 9 (208), pc := s.pc+4}

theorem op99_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 208 0) s = op99 s := by
  evaluateScalar op99
  all_goals try rfl

def op100 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+168) ((reg s 9).setWidth 64), pc := s.pc+4}

theorem op100_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+168) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset .sp 168)) s = op100 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op100
  all_goals try rfl

def op101 (s : State) : State :=
  {s with regs := s.regs.write 9 (88), pc := s.pc+4}

theorem op101_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 88 0) s = op101 s := by
  evaluateScalar op101
  all_goals try rfl

def op102 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+376) ((reg s 9).setWidth 64), pc := s.pc+4}

theorem op102_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+376) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset .sp 376)) s = op102 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op102
  all_goals try rfl

def op103 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.sp+0), pc := s.pc+4}

theorem op103_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) .sp 0 false) s = op103 s := by
  evaluateScalar op103
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

def op104 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp+56), pc := s.pc+4}

theorem op104_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 56 false) s = op104 s := by
  evaluateScalar op104
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

def op105 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp+160), pc := s.pc+4}

theorem op105_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 160 false) s = op105 s := by
  evaluateScalar op105
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

def op106 (s : State) : State :=
  {s with regs := s.regs.write 3 (s.sp+168), pc := s.pc+4}

theorem op106_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 3) .sp 168 false) s = op106 s := by
  evaluateScalar op106
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

def op107 (s : State) : State :=
  {s with regs := s.regs.write 4 (s.sp+376), pc := s.pc+4}

theorem op107_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 4) .sp 376 false) s = op107 s := by
  evaluateScalar op107
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

def op108 (win : Bool) (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(if win then -34144 else 74208)}

theorem op108_eq (win : Bool) (pr : Program) (s : State) :
    pr.evalInst (.bl (if win then -34144 else 74208)) s = op108 win s := by
  evaluateScalar op108
  all_goals try rfl

def op109 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 25), pc := s.pc+4}

theorem op109_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 25) .LSL 0) s = op109 s := by
  evaluateScalar op109
  all_goals try rfl

def op110 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp+400), pc := s.pc+4}

theorem op110_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 400 false) s = op110 s := by
  evaluateScalar op110
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

def op111 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 24), pc := s.pc+4}

theorem op111_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 24) .LSL 0) s = op111 s := by
  evaluateScalar op111
  all_goals try rfl

def op112 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+560) ((reg s 2).setWidth 64), pc := s.pc+4}

theorem op112_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+560) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 2) (.Offset .sp 560)) s = op112 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op112
  all_goals try rfl

def op113 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0+reg s 2), pc := s.pc+4}

theorem op113_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) s = op113 s := by
  evaluateScalar op113
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op114 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+568) ((reg s 2).setWidth 64), pc := s.pc+4}

theorem op114_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+568) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 2) (.Offset .sp 568)) s = op114 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op114
  all_goals try rfl

def op115 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0 ||| reg s 1), pc := s.pc+4}

theorem op115_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) s = op115 s := by
  evaluateScalar op115
  all_goals try rfl

def op116 (s : State) : State :=
  {s with pstate := {n := (reg s 2 &&& 7#64).msb, z := ((reg s 2 &&& 7#64) == 0), c := false, v := false}, pc := s.pc+4}

theorem op116_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) s = op116 s := by
  evaluateScalar op116
  all_goals try rfl

def op117 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op117_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 20) s = op117 s := by
  evaluateScalar op117
  all_goals try rfl

def op118 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp+560), pc := s.pc+4}

theorem op118_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 560 false) s = op118 s := by
  evaluateScalar op118
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

def op119 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-3004)}

theorem op119_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-3004)) s = op119 s := by
  evaluateScalar op119
  all_goals try rfl

def op120 (s : State) : State :=
  {s with regs := s.regs.write 0 ((s.mem.read64 (s.sp+568)).setWidth 64), pc := s.pc+4}

theorem op120_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+568) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 568)) s = op120 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op120
  all_goals try rfl

def op121 (s : State) : State :=
  {s with pc := s.pc+(52)}

theorem op121_eq (pr : Program) (s : State) :
    pr.evalInst (.b 52) s = op121 s := by
  evaluateScalar op121
  all_goals try rfl

def op122 (s : State) : State :=
  {s with regs := s.regs.write 2 ((s.mem.read64 (s.sp+560)).setWidth 64), pc := s.pc+4}

theorem op122_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+560) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 560)) s = op122 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op122
  all_goals try rfl

def op123 (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 2) (~~~8#64) true).2, pc := s.pc+4}

theorem op123_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false) s = op123 s := by
  evaluateScalar op123
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

def op124 (s : State) : State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op124_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CC 20) s = op124 s := by
  evaluateScalar op124
  all_goals try rfl

def op125 (s : State) : State :=
  {s with regs := (s.regs.write 1 (reg s 1+8)).write 3 ((s.mem.read64 (reg s 1)).setWidth 64), pc := s.pc+4}

theorem op125_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 1) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 3) (.PostIndex (.gpr 1) 8)) s = op125 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op125
  all_goals try rfl

def op126 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 0) ((reg s 3).setWidth 64), regs := s.regs.write 0 ((reg s 0+8)), pc := s.pc+4}

theorem op126_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 0) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 3) (.PostIndex (.gpr 0) 8)) s = op126 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op126
  all_goals try rfl

def op127 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 2-8), pc := s.pc+4}

theorem op127_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false) s = op127 s := by
  evaluateScalar op127
  all_goals simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc] <;> simp [BitVec.add_comm]

def op128 (s : State) : State :=
  {s with pc := s.pc+(-20)}

theorem op128_eq (pr : Program) (s : State) :
    pr.evalInst (.b (-20)) s = op128 s := by
  evaluateScalar op128
  all_goals try rfl

def op129 (s : State) : State :=
  if (reg s 2 == 0) then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op129_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 2) 20) s = op129 s := by
  evaluateScalar op129
  all_goals try rfl

def op130 (s : State) : State :=
  {s with regs := (s.regs.write 1 (reg s 1+1)).write 3 ((s.mem.read8 (reg s 1)).setWidth 64), pc := s.pc+4}

theorem op130_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 1) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1)) s = op130 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op130
  all_goals try rfl

def op131 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 0) ((reg s 3).setWidth 8), regs := s.regs.write 0 ((reg s 0+1)), pc := s.pc+4}

theorem op131_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 0) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1)) s = op131 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op131
  all_goals try rfl

def op132 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 2-1), pc := s.pc+4}

theorem op132_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 1 false) s = op132 s := by
  evaluateScalar op132
  all_goals simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc] <;> simp [BitVec.add_comm]

def op133 (s : State) : State :=
  {s with pc := s.pc+(-16)}

theorem op133_eq (pr : Program) (s : State) :
    pr.evalInst (.b (-16)) s = op133 s := by
  evaluateScalar op133
  all_goals try rfl

def op134 (s : State) : State :=
  {s with sp := s.sp+464, pc := s.pc+4}

theorem op134_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .sp .sp 464 false) s = op134 s := by
  evaluateScalar op134
  all_goals try rfl
  all_goals try simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc,BitVec.add_comm]

def op135 (s : State) : State :=
  {s with regs := (s.regs.write 27 (s.mem.read64 (s.sp+80))).write 28 (s.mem.read64 (s.sp+80+8)), pc := s.pc+4}

theorem op135_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+80) 8 = true)
    (h2 : s.mem.canRead (s.sp+80+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) s = op135 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op135
  all_goals try rfl

def op136 (s : State) : State :=
  {s with regs := (s.regs.write 25 (s.mem.read64 (s.sp+64))).write 26 (s.mem.read64 (s.sp+64+8)), pc := s.pc+4}

theorem op136_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+64) 8 = true)
    (h2 : s.mem.canRead (s.sp+64+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) s = op136 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op136
  all_goals try rfl

def op137 (s : State) : State :=
  {s with regs := (s.regs.write 23 (s.mem.read64 (s.sp+48))).write 24 (s.mem.read64 (s.sp+48+8)), pc := s.pc+4}

theorem op137_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+48) 8 = true)
    (h2 : s.mem.canRead (s.sp+48+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) s = op137 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op137
  all_goals try rfl

def op138 (s : State) : State :=
  {s with regs := (s.regs.write 21 (s.mem.read64 (s.sp+32))).write 22 (s.mem.read64 (s.sp+32+8)), pc := s.pc+4}

theorem op138_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true)
    (h2 : s.mem.canRead (s.sp+32+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) s = op138 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op138
  all_goals try rfl

def op139 (s : State) : State :=
  {s with regs := (s.regs.write 19 (s.mem.read64 (s.sp+16))).write 20 (s.mem.read64 (s.sp+16+8)), pc := s.pc+4}

theorem op139_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true)
    (h2 : s.mem.canRead (s.sp+16+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) s = op139 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op139
  all_goals try rfl

def op140 (s : State) : State :=
  {s with sp := s.sp+112, regs := (s.regs.write 29 (s.mem.read64 (s.sp))).write 30 (s.mem.read64 (s.sp+8)), pc := s.pc+4}

theorem op140_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp) 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 112)) s = op140 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op140
  all_goals try rfl

def op141 (s : State) : State :=
  {s with pc := reg s 30}

theorem op141_eq (pr : Program) (s : State) :
    pr.evalInst (.ret (.gpr 30)) s = op141 s := by
  evaluateScalar op141
  all_goals try rfl

end Quic.ExpandLabel.ARM64
