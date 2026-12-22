import Expected.QuicSendVNARM64Program
namespace Quic.SendVN.ARM64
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
  {s with sp := s.sp-144, mem := (s.mem.write64 (s.sp-144) (reg s 29)).write64 (s.sp-144+8) (reg s 30), pc := s.pc+4}

theorem op0_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp-144) 8 = true)
    (h2 : s.mem.canWrite (s.sp-144+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-144))) s = op0 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op0
  all_goals try rfl

def op1 (s : State) : State :=
  {s with regs := s.regs.write 29 (s.sp+0), pc := s.pc+4}

theorem op1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) s = op1 s := by
  evaluateScalar op1
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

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
  {s with regs := s.regs.write 20 (reg s 0), pc := s.pc+4}

theorem op7_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 0) .LSL 0) s = op7 s := by
  evaluateScalar op7
  all_goals try rfl

def op8 (s : State) : State :=
  {s with regs := s.regs.write 9 ((s.mem.read64 (reg s 20+8)).setWidth 64), pc := s.pc+4}

theorem op8_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+8) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 8)) s = op8 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op8
  all_goals try rfl

def op9 (s : State) : State :=
  {s with regs := s.regs.write 10 ((s.mem.read64 (reg s 20+24)).setWidth 64), pc := s.pc+4}

theorem op9_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+24) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 24)) s = op9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op9
  all_goals try rfl

def op10 (s : State) : State :=
  {s with regs := s.regs.write 21 (reg s 9+reg s 10), pc := s.pc+4}

theorem op10_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 21) (.gpr 9) (.gpr 10) .LSL 0) s = op10 s := by
  evaluateScalar op10
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op11 (s : State) : State :=
  {s with regs := s.regs.write 21 (reg s 21+11), pc := s.pc+4}

theorem op11_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 21) (.gpr 21) 11 false) s = op11 s := by
  evaluateScalar op11
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op12 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 21+71), pc := s.pc+4}

theorem op12_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 21) 71 false) s = op12 s := by
  evaluateScalar op12
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op13 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 1 &&& (-8#64)), pc := s.pc+4}

theorem op13_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .AND (.gpr 1) (.gpr 1) (-8)) s = op13 s := by
  evaluateScalar op13
  all_goals try rfl

def op14 (s : State) : State :=
  {s with regs := s.regs.write 0 (1), pc := s.pc+4}

theorem op14_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 1 0) s = op14 s := by
  evaluateScalar op14
  all_goals try rfl

def op15 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.sp+112), pc := s.pc+4}

theorem op15_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 9) .sp 112 false) s = op15 s := by
  evaluateScalar op15
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op16 (s : State) : State :=
  {s with mem := (s.mem.write64 (reg s 9) (reg s 0)).write64 (reg s 9+8) (reg s 1), pc := s.pc+4}

theorem op16_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 9) 8 = true)
    (h1 : s.mem.canWrite (reg s 9+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 0) (.gpr 1) (.Offset (.gpr 9) 0)) s = op16 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op16
  all_goals try rfl

def op17 (s : State) : State :=
  {s with regs := s.regs.write 0 ((s.mem.read64 (reg s 28+8)).setWidth 64), pc := s.pc+4}

theorem op17_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 28+8) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 28) 8)) s = op17 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op17
  all_goals try rfl

def op18 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 9), pc := s.pc+4}

theorem op18_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 9) .LSL 0) s = op18 s := by
  evaluateScalar op18
  all_goals try rfl

def op19 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 9+16), pc := s.pc+4}

theorem op19_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) (.gpr 9) 16 false) s = op19 s := by
  evaluateScalar op19
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op20 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-53648)}

theorem op20_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-53648)) s = op20 s := by
  evaluateScalar op20
  all_goals try rfl

def op21 (s : State) : State :=
  if (reg s 0 != 0) then {s with pc := s.pc+388} else {s with pc := s.pc+4}

theorem op21_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 true (.gpr 0) 388) s = op21 s := by
  evaluateScalar op21
  all_goals try rfl

def op22 (s : State) : State :=
  {s with regs := s.regs.write 0 ((s.mem.read64 (s.sp+128)).setWidth 64), pc := s.pc+4}

theorem op22_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+128) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 128)) s = op22 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op22
  all_goals try rfl

def op23 (s : State) : State :=
  {s with regs := s.regs.write 9 ((s.mem.read64 (reg s 28+8)).setWidth 64), pc := s.pc+4}

theorem op23_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 28+8) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 28) 8)) s = op23 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op23
  all_goals try rfl

def op24 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 9+reg s 0), pc := s.pc+4}

theorem op24_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 0) (.gpr 9) (.gpr 0) .LSL 0) s = op24 s := by
  evaluateScalar op24
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op25 (s : State) : State :=
  {s with regs := s.regs.write 22 (reg s 0), pc := s.pc+4}

theorem op25_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 0) .LSL 0) s = op25 s := by
  evaluateScalar op25
  all_goals try rfl

def op26 (s : State) : State :=
  {s with regs := s.regs.write 9 ((s.mem.read64 (reg s 23+16)).setWidth 64), pc := s.pc+4}

theorem op26_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 23+16) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 23) 16)) s = op26 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op26
  all_goals try rfl

def op27 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 22+16) ((reg s 9).setWidth 64), pc := s.pc+4}

theorem op27_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 22+16) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 22) 16)) s = op27 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op27
  all_goals try rfl

def op28 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 22+24), pc := s.pc+4}

theorem op28_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) (.gpr 22) 24 false) s = op28 s := by
  evaluateScalar op28
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op29 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 23+24), pc := s.pc+4}

theorem op29_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 24 false) s = op29 s := by
  evaluateScalar op29
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op30 (s : State) : State :=
  {s with regs := s.regs.write 2 (32), pc := s.pc+4}

theorem op30_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 2) 32 0) s = op30 s := by
  evaluateScalar op30
  all_goals try rfl

def op31 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+96) ((reg s 2).setWidth 64), pc := s.pc+4}

theorem op31_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+96) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 2) (.Offset .sp 96)) s = op31 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op31
  all_goals try rfl

def op32 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0+reg s 2), pc := s.pc+4}

theorem op32_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) s = op32 s := by
  evaluateScalar op32
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op33 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+104) ((reg s 2).setWidth 64), pc := s.pc+4}

theorem op33_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+104) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 2) (.Offset .sp 104)) s = op33 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op33
  all_goals try rfl

def op34 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0 ||| reg s 1), pc := s.pc+4}

theorem op34_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) s = op34 s := by
  evaluateScalar op34
  all_goals try rfl

def op35 (s : State) : State :=
  {s with pstate := {n := (reg s 2 &&& 7#64).msb, z := ((reg s 2 &&& 7#64) == 0), c := false, v := false}, pc := s.pc+4}

theorem op35_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) s = op35 s := by
  evaluateScalar op35
  all_goals try rfl

def op36 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op36_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 20) s = op36 s := by
  evaluateScalar op36
  all_goals try rfl

def op37 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp+96), pc := s.pc+4}

theorem op37_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 96 false) s = op37 s := by
  evaluateScalar op37
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op38 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-54840)}

theorem op38_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-54840)) s = op38 s := by
  evaluateScalar op38
  all_goals try rfl

def op39 (s : State) : State :=
  {s with regs := s.regs.write 0 ((s.mem.read64 (s.sp+104)).setWidth 64), pc := s.pc+4}

theorem op39_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+104) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 104)) s = op39 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op39
  all_goals try rfl

def op40 (s : State) : State :=
  {s with pc := s.pc+(52)}

theorem op40_eq (pr : Program) (s : State) :
    pr.evalInst (.b 52) s = op40 s := by
  evaluateScalar op40
  all_goals try rfl

def op41 (s : State) : State :=
  {s with regs := s.regs.write 2 ((s.mem.read64 (s.sp+96)).setWidth 64), pc := s.pc+4}

theorem op41_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+96) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 96)) s = op41 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op41
  all_goals try rfl

def op42 (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 2) (~~~8#64) true).2, pc := s.pc+4}

theorem op42_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false) s = op42 s := by
  evaluateScalar op42
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op43 (s : State) : State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op43_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CC 20) s = op43 s := by
  evaluateScalar op43
  all_goals try rfl

def op44 (s : State) : State :=
  {s with regs := (s.regs.write 1 (reg s 1+8)).write 3 ((s.mem.read64 (reg s 1)).setWidth 64), pc := s.pc+4}

theorem op44_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 1) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 3) (.PostIndex (.gpr 1) 8)) s = op44 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op44
  all_goals try rfl

def op45 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 0) ((reg s 3).setWidth 64), regs := s.regs.write 0 ((reg s 0+8)), pc := s.pc+4}

theorem op45_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 0) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 3) (.PostIndex (.gpr 0) 8)) s = op45 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op45
  all_goals try rfl

def op46 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 2-8), pc := s.pc+4}

theorem op46_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false) s = op46 s := by
  evaluateScalar op46
  all_goals simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc] <;> simp [BitVec.add_comm]

def op47 (s : State) : State :=
  {s with pc := s.pc+(-20)}

theorem op47_eq (pr : Program) (s : State) :
    pr.evalInst (.b (-20)) s = op47 s := by
  evaluateScalar op47
  all_goals try rfl

def op48 (s : State) : State :=
  if (reg s 2 == 0) then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op48_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 2) 20) s = op48 s := by
  evaluateScalar op48
  all_goals try rfl

def op49 (s : State) : State :=
  {s with regs := (s.regs.write 1 (reg s 1+1)).write 3 ((s.mem.read8 (reg s 1)).setWidth 64), pc := s.pc+4}

theorem op49_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 1) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1)) s = op49 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op49
  all_goals try rfl

def op50 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 0) ((reg s 3).setWidth 8), regs := s.regs.write 0 ((reg s 0+1)), pc := s.pc+4}

theorem op50_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 0) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1)) s = op50 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op50
  all_goals try rfl

def op51 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 2-1), pc := s.pc+4}

theorem op51_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 1 false) s = op51 s := by
  evaluateScalar op51
  all_goals simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc] <;> simp [BitVec.add_comm]

def op52 (s : State) : State :=
  {s with pc := s.pc+(-16)}

theorem op52_eq (pr : Program) (s : State) :
    pr.evalInst (.b (-16)) s = op52 s := by
  evaluateScalar op52
  all_goals try rfl

def op53 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 22+56) ((reg s 21).setWidth 64), pc := s.pc+4}

theorem op53_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 22+56) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 21) (.Offset (.gpr 22) 56)) s = op53 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op53
  all_goals try rfl

def op54 (s : State) : State :=
  {s with regs := s.regs.write 24 (reg s 22+64), pc := s.pc+4}

theorem op54_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 24) (.gpr 22) 64 false) s = op54 s := by
  evaluateScalar op54
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op55 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 24), pc := s.pc+4}

theorem op55_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 24) .LSL 0) s = op55 s := by
  evaluateScalar op55
  all_goals try rfl

def op56 (s : State) : State :=
  {s with regs := s.regs.write 1 (1), pc := s.pc+4}

theorem op56_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 1) 1 0) s = op56 s := by
  evaluateScalar op56
  all_goals try rfl

def op57 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-54212)}

theorem op57_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-54212)) s = op57 s := by
  evaluateScalar op57
  all_goals try rfl

def op58 (s : State) : State :=
  {s with regs := s.regs.write 9 ((s.mem.read8 (reg s 24)).setWidth 64), pc := s.pc+4}

theorem op58_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 24) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 24) 0)) s = op58 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op58
  all_goals try rfl

def op59 (s : State) : State :=
  {s with regs := s.regs.write 9 ((((reg s 9).setWidth 32 ||| 128#32).setWidth 64)), pc := s.pc+4}

theorem op59_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W32 .ORR (.gpr 9) (.gpr 9) 549755814016) s = op59 s := by
  evaluateScalar op59
  all_goals try rfl

def op60 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 24) ((reg s 9).setWidth 8), pc := s.pc+4}

theorem op60_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 24) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 9) (.Offset (.gpr 24) 0)) s = op60 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op60
  all_goals try rfl

def op61 (s : State) : State :=
  {s with mem := s.mem.write32 (reg s 24+1) (0), pc := s.pc+4}

theorem op61_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 24+1) 4 = true) :
    pr.evalInst (.str .W32 .xzr (.UnscaledOffset (.gpr 24) 1)) s = op61 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op61
  all_goals try rfl

def op62 (s : State) : State :=
  {s with regs := s.regs.write 2 ((s.mem.read64 (reg s 20+24)).setWidth 64), pc := s.pc+4}

theorem op62_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+24) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 20) 24)) s = op62 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op62
  all_goals try rfl

def op63 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 24+5) ((reg s 2).setWidth 8), pc := s.pc+4}

theorem op63_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 24+5) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 2) (.Offset (.gpr 24) 5)) s = op63 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op63
  all_goals try rfl

def op64 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 24+6), pc := s.pc+4}

theorem op64_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) (.gpr 24) 6 false) s = op64 s := by
  evaluateScalar op64
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op65 (s : State) : State :=
  {s with regs := s.regs.write 1 ((s.mem.read64 (reg s 20+16)).setWidth 64), pc := s.pc+4}

theorem op65_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+16) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 20) 16)) s = op65 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op65
  all_goals try rfl

def op73 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-54980)}

theorem op73_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-54980)) s = op73 s := by
  evaluateScalar op73
  all_goals try rfl

def op88 (s : State) : State :=
  {s with regs := s.regs.write 2 ((s.mem.read64 (reg s 20+8)).setWidth 64), pc := s.pc+4}

theorem op88_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+8) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 20) 8)) s = op88 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op88
  all_goals try rfl

def op89 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 0) ((reg s 2).setWidth 8), regs := s.regs.write 0 ((reg s 0+1)), pc := s.pc+4}

theorem op89_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 0) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 2) (.PostIndex (.gpr 0) 1)) s = op89 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op89
  all_goals try rfl

def op90 (s : State) : State :=
  {s with regs := s.regs.write 1 ((s.mem.read64 (reg s 20)).setWidth 64), pc := s.pc+4}

theorem op90_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 20) 0)) s = op90 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op90
  all_goals try rfl

def op98 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-55080)}

theorem op98_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-55080)) s = op98 s := by
  evaluateScalar op98
  all_goals try rfl

def op113 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 0) (0), pc := s.pc+4}

theorem op113_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 0) 1 = true) :
    pr.evalInst (.str .B8 .xzr (.Offset (.gpr 0) 0)) s = op113 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op113
  all_goals try rfl

def op114 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 0+1) (0), pc := s.pc+4}

theorem op114_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 0+1) 1 = true) :
    pr.evalInst (.str .B8 .xzr (.Offset (.gpr 0) 1)) s = op114 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op114
  all_goals try rfl

def op115 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 0+2) (0), pc := s.pc+4}

theorem op115_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 0+2) 1 = true) :
    pr.evalInst (.str .B8 .xzr (.Offset (.gpr 0) 2)) s = op115 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op115
  all_goals try rfl

def op116 (s : State) : State :=
  {s with regs := s.regs.write 9 (1), pc := s.pc+4}

theorem op116_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W32 .MOVZ (.gpr 9) 1 0) s = op116 s := by
  evaluateScalar op116
  all_goals try rfl

def op117 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 0+3) ((reg s 9).setWidth 8), pc := s.pc+4}

theorem op117_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 0+3) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 9) (.Offset (.gpr 0) 3)) s = op117 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op117
  all_goals try rfl

def op118 (s : State) : State :=
  {s with regs := (s.regs.write 27 (s.mem.read64 (s.sp+80))).write 28 (s.mem.read64 (s.sp+80+8)), pc := s.pc+4}

theorem op118_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+80) 8 = true)
    (h2 : s.mem.canRead (s.sp+80+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) s = op118 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op118
  all_goals try rfl

def op119 (s : State) : State :=
  {s with regs := (s.regs.write 25 (s.mem.read64 (s.sp+64))).write 26 (s.mem.read64 (s.sp+64+8)), pc := s.pc+4}

theorem op119_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+64) 8 = true)
    (h2 : s.mem.canRead (s.sp+64+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) s = op119 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op119
  all_goals try rfl

def op120 (s : State) : State :=
  {s with regs := (s.regs.write 23 (s.mem.read64 (s.sp+48))).write 24 (s.mem.read64 (s.sp+48+8)), pc := s.pc+4}

theorem op120_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+48) 8 = true)
    (h2 : s.mem.canRead (s.sp+48+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) s = op120 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op120
  all_goals try rfl

def op121 (s : State) : State :=
  {s with regs := (s.regs.write 21 (s.mem.read64 (s.sp+32))).write 22 (s.mem.read64 (s.sp+32+8)), pc := s.pc+4}

theorem op121_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true)
    (h2 : s.mem.canRead (s.sp+32+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) s = op121 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op121
  all_goals try rfl

def op122 (s : State) : State :=
  {s with regs := (s.regs.write 19 (s.mem.read64 (s.sp+16))).write 20 (s.mem.read64 (s.sp+16+8)), pc := s.pc+4}

theorem op122_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true)
    (h2 : s.mem.canRead (s.sp+16+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) s = op122 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op122
  all_goals try rfl

def op123 (s : State) : State :=
  {s with sp := s.sp+144, regs := (s.regs.write 29 (s.mem.read64 (s.sp))).write 30 (s.mem.read64 (s.sp+8)), pc := s.pc+4}

theorem op123_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp) 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 144)) s = op123 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op123
  all_goals try rfl

def op124 (s : State) : State :=
  {s with pc := reg s 30}

theorem op124_eq (pr : Program) (s : State) :
    pr.evalInst (.ret (.gpr 30)) s = op124 s := by
  evaluateScalar op124
  all_goals try rfl

end Quic.SendVN.ARM64
