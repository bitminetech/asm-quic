import Expected.QuicOnFinARM64Program
namespace Quic.OnFin.ARM64
open Arm64 Quic.Baseline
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
  {s with sp := s.sp-96, mem := (s.mem.write64 (s.sp-96) (reg s 29)).write64 (s.sp-96+8) (reg s 30), pc := s.pc+4}

theorem op0_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp-96) 8 = true)
    (h2 : s.mem.canWrite (s.sp-96+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-96))) s = op0 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op0
  all_goals try rfl

def op1 (s : State) : State :=
  {s with regs := s.regs.write 29 (s.sp+0), pc := s.pc+4}

theorem op1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) s = op1 s := by
  evaluateScalar op1
  all_goals try rfl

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
  {s with sp := s.sp-80, pc := s.pc+4}

theorem op7_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB .sp .sp 80 false) s = op7 s := by
  evaluateScalar op7
  all_goals simp [BitVec.neg_eq_not_add, BitVec.add_assoc, BitVec.add_comm] <;> first | bv_omega | (congr 1 <;> bv_omega)

def op8 (s : State) : State :=
  {s with regs := s.regs.write 21 (reg s 0), pc := s.pc+4}

theorem op8_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 0) .LSL 0) s = op8 s := by
  evaluateScalar op8
  all_goals try rfl

def op9 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 1-reg s 0), pc := s.pc+4}

theorem op9_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 9) (.gpr 1) (.gpr 0) .LSL 0) s = op9 s := by
  evaluateScalar op9
  all_goals simp [BitVec.neg_eq_not_add, BitVec.add_assoc, BitVec.add_comm] <;> first | bv_omega | (congr 1 <;> bv_omega)

def op10 (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~32#64) true).2, pc := s.pc+4}

theorem op10_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 9) 32 false) s = op10 s := by
  evaluateScalar op10
  all_goals try rfl

def op11 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(132)} else {s with pc := s.pc+4}

theorem op11_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 132) s = op11 s := by
  evaluateScalar op11
  all_goals try rfl

def op12 (s : State) : State :=
  {s with regs := s.regs.write 22 (reg s 20+616), pc := s.pc+4}

theorem op12_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 22) (.gpr 20) 616 false) s = op12 s := by
  evaluateScalar op12
  all_goals rw [BitVec.add_comm]

def op13 (s : State) : State :=
  {s with regs := (s.regs.write 23 (s.mem.read64 (reg s 22+0))).write 24 (s.mem.read64 (reg s 22+0+8)), pc := s.pc+4}

theorem op13_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 22+0) 8 = true)
    (h1 : s.mem.canRead (reg s 22+0+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset (.gpr 22) 0)) s = op13 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op13
  all_goals try rfl

def op14 (s : State) : State :=
  {s with regs := (s.regs.write 25 (s.mem.read64 (reg s 22+16))).write 26 (s.mem.read64 (reg s 22+16+8)), pc := s.pc+4}

theorem op14_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 22+16) 8 = true)
    (h1 : s.mem.canRead (reg s 22+16+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset (.gpr 22) 16)) s = op14 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op14
  all_goals try rfl

def op15 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 2), pc := s.pc+4}

theorem op15_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 2) .LSL 0) s = op15 s := by
  evaluateScalar op15
  all_goals try rfl

def op16 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp), pc := s.pc+4}

theorem op16_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 0 false) s = op16 s := by
  evaluateScalar op16
  all_goals try rfl

def op17 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-11668)}

theorem op17_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-11668)) s = op17 s := by
  evaluateScalar op17
  all_goals try rfl

def op18 (s : State) : State :=
  {s with mem := (s.mem.write64 (reg s 22+0) (reg s 23)).write64 (reg s 22+0+8) (reg s 24), pc := s.pc+4}

theorem op18_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 22+0) 8 = true)
    (h1 : s.mem.canWrite (reg s 22+0+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 23) (.gpr 24) (.Offset (.gpr 22) 0)) s = op18 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op18
  all_goals try rfl

def op19 (s : State) : State :=
  {s with mem := (s.mem.write64 (reg s 22+16) (reg s 25)).write64 (reg s 22+16+8) (reg s 26), pc := s.pc+4}

theorem op19_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 22+16) 8 = true)
    (h1 : s.mem.canWrite (reg s 22+16+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 25) (.gpr 26) (.Offset (.gpr 22) 16)) s = op19 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op19
  all_goals try rfl

def op20 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 21), pc := s.pc+4}

theorem op20_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 21) .LSL 0) s = op20 s := by
  evaluateScalar op20
  all_goals try rfl

def op21 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp), pc := s.pc+4}

theorem op21_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 0 false) s = op21 s := by
  evaluateScalar op21
  all_goals try rfl

def op22 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.sp+32), pc := s.pc+4}

theorem op22_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 9) .sp 32 false) s = op22 s := by
  evaluateScalar op22
  all_goals rw [BitVec.add_comm]

def op23 (s : State) : State :=
  {s with regs := s.regs.write 10 (32), pc := s.pc+4}

theorem op23_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 10) 32 0) s = op23 s := by
  evaluateScalar op23
  all_goals try rfl

def op24 (s : State) : State :=
  {s with regs := (s.regs.write 0 (reg s 0+1)).write 11 ((s.mem.read8 (reg s 0)).setWidth 64), pc := s.pc+4}

theorem op24_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 0) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 11) (.PostIndex (.gpr 0) 1)) s = op24 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op24
  all_goals try rfl

def op25 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 9+1), mem := s.mem.write8 (reg s 9) ((reg s 11).setWidth 8), pc := s.pc+4}

theorem op25_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 9) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 11) (.PostIndex (.gpr 9) 1)) s = op25 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op25
  all_goals try rfl

def op26 (s : State) : State :=
  {s with regs := s.regs.write 10 (reg s 10-1), pstate := (AddWithCarry64 (reg s 10) (~~~1#64) true).2, pc := s.pc+4}

theorem op26_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS (.gpr 10) (.gpr 10) 1 false) s = op26 s := by
  evaluateScalar op26
  all_goals simp [BitVec.neg_eq_not_add, BitVec.add_assoc, BitVec.add_comm] <;> first | bv_omega | (congr 1 <;> bv_omega)

def op27 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-12)} else {s with pc := s.pc+4}

theorem op27_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE (-12)) s = op27 s := by
  evaluateScalar op27
  all_goals try rfl

def op28 (s : State) : State :=
  {s with regs := s.regs.write 11 (0), pc := s.pc+4}

theorem op28_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W32 .ORR (.gpr 11) .xzr .xzr .LSL 0) s = op28 s := by
  evaluateScalar op28
  all_goals try rfl

def op29 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.sp+32), pc := s.pc+4}

theorem op29_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) .sp 32 false) s = op29 s := by
  evaluateScalar op29
  all_goals rw [BitVec.add_comm]

def op30 (s : State) : State :=
  {s with regs := s.regs.write 2 (32), pc := s.pc+4}

theorem op30_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 2) 32 0) s = op30 s := by
  evaluateScalar op30
  all_goals try rfl

def op31 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+64) (reg s 2), pc := s.pc+4}

theorem op31_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+64) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 2) (.Offset .sp 64)) s = op31 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op31
  all_goals try rfl

def op32 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp+64), pc := s.pc+4}

theorem op32_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 64 false) s = op32 s := by
  evaluateScalar op32
  all_goals rw [BitVec.add_comm]

def op33 (s : State) : State :=
  {s with regs := s.regs.write 3 (s.sp+72), pc := s.pc+4}

theorem op33_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 3) .sp 72 false) s = op33 s := by
  evaluateScalar op33
  all_goals rw [BitVec.add_comm]

def op34 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-31912)}

theorem op34_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-31912)) s = op34 s := by
  evaluateScalar op34
  all_goals try rfl

def op35 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+72)), pc := s.pc+4}

theorem op35_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+72) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 72)) s = op35 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op35
  all_goals try rfl

def op36 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 0-1), pc := s.pc+4}

theorem op36_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB (.gpr 0) (.gpr 0) 1 false) s = op36 s := by
  evaluateScalar op36
  all_goals simp [BitVec.neg_eq_not_add, BitVec.add_assoc, BitVec.add_comm] <;> first | bv_omega | (congr 1 <;> bv_omega)

def op37 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+0) 0).write64 (s.sp+0+8) 0, pc := s.pc+4}

theorem op37_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+0) 8 = true)
    (h2 : s.mem.canWrite (s.sp+0+8) 8 = true) :
    pr.evalInst (.stp .W64 .xzr .xzr (.Offset .sp 0)) s = op37 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op37
  all_goals try rfl

def op38 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+16) 0).write64 (s.sp+16+8) 0, pc := s.pc+4}

theorem op38_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+16) 8 = true)
    (h2 : s.mem.canWrite (s.sp+16+8) 8 = true) :
    pr.evalInst (.stp .W64 .xzr .xzr (.Offset .sp 16)) s = op38 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op38
  all_goals try rfl

def op39 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+32) 0).write64 (s.sp+32+8) 0, pc := s.pc+4}

theorem op39_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+32) 8 = true)
    (h2 : s.mem.canWrite (s.sp+32+8) 8 = true) :
    pr.evalInst (.stp .W64 .xzr .xzr (.Offset .sp 32)) s = op39 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op39
  all_goals try rfl

def op40 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+48) 0).write64 (s.sp+48+8) 0, pc := s.pc+4}

theorem op40_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+48) 8 = true)
    (h2 : s.mem.canWrite (s.sp+48+8) 8 = true) :
    pr.evalInst (.stp .W64 .xzr .xzr (.Offset .sp 48)) s = op40 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op40
  all_goals try rfl

def op41 (s : State) : State :=
  {s with regs := s.regs.write 9 (307), pc := s.pc+4}

theorem op41_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 307 0) s = op41 s := by
  evaluateScalar op41
  all_goals try rfl

def op42 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 0 &&& reg s 9), pc := s.pc+4}

theorem op42_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .AND (.gpr 0) (.gpr 0) (.gpr 9) .LSL 0) s = op42 s := by
  evaluateScalar op42
  all_goals try rfl

def op43 (s : State) : State :=
  {s with pc := s.pc+8}

theorem op43_eq (pr : Program) (s : State) :
    pr.evalInst (.b 8) s = op43 s := by
  evaluateScalar op43
  all_goals try rfl

def op44 (s : State) : State :=
  {s with regs := s.regs.write 0 (306), pc := s.pc+4}

theorem op44_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 306 0) s = op44 s := by
  evaluateScalar op44
  all_goals try rfl

def op45 (s : State) : State :=
  {s with sp := s.sp+80, pc := s.pc+4}

theorem op45_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .sp .sp 80 false) s = op45 s := by
  evaluateScalar op45
  all_goals rw [BitVec.add_comm]

def op46 (s : State) : State :=
  {s with regs := (s.regs.write 27 (s.mem.read64 (s.sp+80))).write 28 (s.mem.read64 (s.sp+80+8)), pc := s.pc+4}

theorem op46_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+80) 8 = true)
    (h2 : s.mem.canRead (s.sp+80+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) s = op46 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op46
  all_goals try rfl

def op47 (s : State) : State :=
  {s with regs := (s.regs.write 25 (s.mem.read64 (s.sp+64))).write 26 (s.mem.read64 (s.sp+64+8)), pc := s.pc+4}

theorem op47_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+64) 8 = true)
    (h2 : s.mem.canRead (s.sp+64+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) s = op47 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op47
  all_goals try rfl

def op48 (s : State) : State :=
  {s with regs := (s.regs.write 23 (s.mem.read64 (s.sp+48))).write 24 (s.mem.read64 (s.sp+48+8)), pc := s.pc+4}

theorem op48_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+48) 8 = true)
    (h2 : s.mem.canRead (s.sp+48+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) s = op48 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op48
  all_goals try rfl

def op49 (s : State) : State :=
  {s with regs := (s.regs.write 21 (s.mem.read64 (s.sp+32))).write 22 (s.mem.read64 (s.sp+32+8)), pc := s.pc+4}

theorem op49_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true)
    (h2 : s.mem.canRead (s.sp+32+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) s = op49 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op49
  all_goals try rfl

def op50 (s : State) : State :=
  {s with regs := (s.regs.write 19 (s.mem.read64 (s.sp+16))).write 20 (s.mem.read64 (s.sp+16+8)), pc := s.pc+4}

theorem op50_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true)
    (h2 : s.mem.canRead (s.sp+16+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) s = op50 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op50
  all_goals try rfl

def op51 (s : State) : State :=
  {s with sp := s.sp+96, regs := (s.regs.write 29 (s.mem.read64 (s.sp))).write 30 (s.mem.read64 (s.sp+8)), pc := s.pc+4}

theorem op51_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp) 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 96)) s = op51 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op51
  all_goals try rfl

def op52 (s : State) : State :=
  {s with pc := reg s 30}

theorem op52_eq (pr : Program) (s : State) :
    pr.evalInst (.ret (.gpr 30)) s = op52 s := by
  evaluateScalar op52
  all_goals try rfl


end Quic.OnFin.ARM64
