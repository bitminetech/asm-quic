import Proofs.QuicInitialDeriveARM64Restore
import Proofs.QuicInitialDeriveAllocation
namespace Quic.InitialDerive.ARM64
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


def op8 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 0), pc := s.pc+4}

theorem op8_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 0) .LSL 0) s = op8 s := by
  evaluateScalar op8
  all_goals try rfl

def op9 (s : State) : State :=
  {s with regs := s.regs.write 19 (reg s 1), pc := s.pc+4}

theorem op9_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 1) .LSL 0) s = op9 s := by
  evaluateScalar op9
  all_goals try rfl

def op10 (s : State) : State :=
  {s with regs := s.regs.write 21 (s.mem.read64 (reg s 19)), pc := s.pc+4}

theorem op10_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 21) (.Offset (.gpr 19) 0)) s = op10 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op10
  all_goals try rfl

def op11 (s : State) : State :=
  {s with regs := s.regs.write 10 (20), pc := s.pc+4}

theorem op11_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 10) 20 0) s = op11 s := by
  evaluateScalar op11
  all_goals try rfl

def op12 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+16) (reg s 10), pc := s.pc+4}

theorem op12_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+16) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 10) (.Offset .sp 16)) s = op12 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op12
  all_goals try rfl

def op13 (s : State) : State :=
  {s with regs := s.regs.write 17 (48), pc := s.pc+4}

theorem op13_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 17) 48 0) s = op13 s := by
  evaluateScalar op13
  all_goals try rfl

def op14 (s : State) : State :=
  {s with regs := s.regs.write 17 (reg s 17 &&& ~~~(65535#64 <<< 16)), pc := s.pc+4}

theorem op14_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 17) 0 16) s = op14 s := by
  evaluateScalar op14
  all_goals try rfl

def op15 (s : State) : State :=
  {s with regs := s.regs.write 17 (reg s 17 &&& ~~~(65535#64 <<< 32)), pc := s.pc+4}

theorem op15_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 17) 0 32) s = op15 s := by
  evaluateScalar op15
  all_goals try rfl

def op16 (s : State) : State :=
  {s with regs := s.regs.write 17 (reg s 17 &&& ~~~(65535#64 <<< 48)), pc := s.pc+4}

theorem op16_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 17) 0 48) s = op16 s := by
  evaluateScalar op16
  all_goals try rfl

def op17 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+0) (reg s 17), pc := s.pc+4}

theorem op17_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+0) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 17) (.Offset .sp 0)) s = op17 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op17
  all_goals try rfl

def op18 (s : State) : State :=
  {s with regs := s.regs.write 17 (24), pc := s.pc+4}

theorem op18_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 17) 24 0) s = op18 s := by
  evaluateScalar op18
  all_goals try rfl

def op19 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+8) (reg s 17), pc := s.pc+4}

theorem op19_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+8) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 17) (.Offset .sp 8)) s = op19 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op19
  all_goals try rfl

def op20 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.sp+24), pc := s.pc+4}

theorem op20_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) .sp 24 false) s = op20 s := by
  evaluateScalar op20
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op21 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.pc+4388), pc := s.pc+4}

theorem op21_eq (pr : Program) (s : State) :
    pr.evalInst (.adr false (.gpr 1) 4388) s = op21 s := by
  evaluateScalar op21
  all_goals try rfl

def op22 (s : State) : State :=
  {s with regs := s.regs.write 2 (20), pc := s.pc+4}

theorem op22_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 2) 20 0) s = op22 s := by
  evaluateScalar op22
  all_goals try rfl

def op23 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+384) (reg s 2), pc := s.pc+4}

theorem op23_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+384) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 2) (.Offset .sp 384)) s = op23 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op23
  all_goals try rfl

def op24 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0+reg s 2), pc := s.pc+4}

theorem op24_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) s = op24 s := by
  evaluateScalar op24
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op25 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+392) (reg s 2), pc := s.pc+4}

theorem op25_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+392) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 2) (.Offset .sp 392)) s = op25 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op25
  all_goals try rfl

def op26 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0 ||| reg s 1), pc := s.pc+4}

theorem op26_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) s = op26 s := by
  evaluateScalar op26
  all_goals try rfl

def op27 (s : State) : State :=
  {s with pstate := {n := (reg s 2 &&& 7#64).msb, z := ((reg s 2 &&& 7#64) == 0), c := false, v := false}, pc := s.pc+4}

theorem op27_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) s = op27 s := by
  evaluateScalar op27
  all_goals try rfl

def op28 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op28_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 20) s = op28 s := by
  evaluateScalar op28
  all_goals try rfl

def op29 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp+384), pc := s.pc+4}

theorem op29_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 384 false) s = op29 s := by
  evaluateScalar op29
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op30 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-3496)}

theorem op30_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-3496)) s = op30 s := by
  evaluateScalar op30
  all_goals try rfl

def op31 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+392)), pc := s.pc+4}

theorem op31_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+392) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 392)) s = op31 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op31
  all_goals try rfl

def op32 (s : State) : State :=
  {s with pc := s.pc+52}

theorem op32_eq (pr : Program) (s : State) :
    pr.evalInst (.b 52) s = op32 s := by
  evaluateScalar op32
  all_goals try rfl

def op45 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+64) (reg s 21), pc := s.pc+4}

theorem op45_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+64) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 21) (.Offset .sp 64)) s = op45 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op45
  all_goals try rfl

def op46 (s : State) : State :=
  {s with regs := s.regs.write 17 (48), pc := s.pc+4}

theorem op46_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 17) 48 0) s = op46 s := by
  evaluateScalar op46
  all_goals try rfl

def op47 (s : State) : State :=
  {s with regs := s.regs.write 17 (reg s 17 &&& ~~~(65535#64 <<< 16)), pc := s.pc+4}

theorem op47_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 17) 0 16) s = op47 s := by
  evaluateScalar op47
  all_goals try rfl

def op48 (s : State) : State :=
  {s with regs := s.regs.write 17 (reg s 17 &&& ~~~(65535#64 <<< 32)), pc := s.pc+4}

theorem op48_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 17) 0 32) s = op48 s := by
  evaluateScalar op48
  all_goals try rfl

def op49 (s : State) : State :=
  {s with regs := s.regs.write 17 (reg s 17 &&& ~~~(65535#64 <<< 48)), pc := s.pc+4}

theorem op49_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 17) 0 48) s = op49 s := by
  evaluateScalar op49
  all_goals try rfl

def op50 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+48) (reg s 17), pc := s.pc+4}

theorem op50_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+48) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 17) (.Offset .sp 48)) s = op50 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op50
  all_goals try rfl

def op51 (s : State) : State :=
  {s with regs := s.regs.write 17 (24), pc := s.pc+4}

theorem op51_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 17) 24 0) s = op51 s := by
  evaluateScalar op51
  all_goals try rfl

def op52 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+56) (reg s 17), pc := s.pc+4}

theorem op52_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+56) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 17) (.Offset .sp 56)) s = op52 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op52
  all_goals try rfl

def op53 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.sp+72), pc := s.pc+4}

theorem op53_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) .sp 72 false) s = op53 s := by
  evaluateScalar op53
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op54 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 19+8), pc := s.pc+4}

theorem op54_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 19) 8 false) s = op54 s := by
  evaluateScalar op54
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op55 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 21), pc := s.pc+4}

theorem op55_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 21) .LSL 0) s = op55 s := by
  evaluateScalar op55
  all_goals try rfl

def op56 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+384) (reg s 2), pc := s.pc+4}

theorem op56_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+384) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 2) (.Offset .sp 384)) s = op56 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op56
  all_goals try rfl

def op57 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0+reg s 2), pc := s.pc+4}

theorem op57_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) s = op57 s := by
  evaluateScalar op57
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op58 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+392) (reg s 2), pc := s.pc+4}

theorem op58_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+392) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 2) (.Offset .sp 392)) s = op58 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op58
  all_goals try rfl

def op59 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0 ||| reg s 1), pc := s.pc+4}

theorem op59_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) s = op59 s := by
  evaluateScalar op59
  all_goals try rfl

def op60 (s : State) : State :=
  {s with pstate := {n := (reg s 2 &&& 7#64).msb, z := ((reg s 2 &&& 7#64) == 0), c := false, v := false}, pc := s.pc+4}

theorem op60_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) s = op60 s := by
  evaluateScalar op60
  all_goals try rfl

def op61 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op61_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 20) s = op61 s := by
  evaluateScalar op61
  all_goals try rfl

def op62 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp+384), pc := s.pc+4}

theorem op62_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 384 false) s = op62 s := by
  evaluateScalar op62
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op63 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-3628)}

theorem op63_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-3628)) s = op63 s := by
  evaluateScalar op63
  all_goals try rfl

def op64 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+392)), pc := s.pc+4}

theorem op64_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+392) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 392)) s = op64 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op64
  all_goals try rfl

def op65 (s : State) : State :=
  {s with pc := s.pc+52}

theorem op65_eq (pr : Program) (s : State) :
    pr.evalInst (.b 52) s = op65 s := by
  evaluateScalar op65
  all_goals try rfl

def op78 (s : State) : State :=
  {s with regs := s.regs.write 9 (128), pc := s.pc+4}

theorem op78_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 128 0) s = op78 s := by
  evaluateScalar op78
  all_goals try rfl

def op79 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+160) (reg s 9), pc := s.pc+4}

theorem op79_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+160) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset .sp 160)) s = op79 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op79
  all_goals try rfl

def op80 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.sp+0), pc := s.pc+4}

theorem op80_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) .sp 0 false) s = op80 s := by
  evaluateScalar op80
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op81 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp+48), pc := s.pc+4}

theorem op81_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 48 false) s = op81 s := by
  evaluateScalar op81
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op82 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp+160), pc := s.pc+4}

theorem op82_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 160 false) s = op82 s := by
  evaluateScalar op82
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op83 (s : State) : State :=
  {s with regs := s.regs.write 3 (s.sp+96), pc := s.pc+4}

theorem op83_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 3) .sp 96 false) s = op83 s := by
  evaluateScalar op83
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op84 (win : Bool) (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(if win then -34928 else 73424)}

theorem op84_eq (win : Bool) (pr : Program) (s : State) :
    pr.evalInst (.bl (if win then -34928 else 73424)) s = op84 win s := by
  evaluateScalar op84
  all_goals try rfl

def op85 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.sp+96), pc := s.pc+4}

theorem op85_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) s = op85 s := by
  evaluateScalar op85
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op86 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.pc+4148), pc := s.pc+4}

theorem op86_eq (pr : Program) (s : State) :
    pr.evalInst (.adr false (.gpr 1) 4148) s = op86 s := by
  evaluateScalar op86
  all_goals try rfl

def op87 (s : State) : State :=
  {s with regs := s.regs.write 2 (9), pc := s.pc+4}

theorem op87_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 2) 9 0) s = op87 s := by
  evaluateScalar op87
  all_goals try rfl

def op88 (s : State) : State :=
  {s with regs := s.regs.write 3 (0), pc := s.pc+4}

theorem op88_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 3) 0 0) s = op88 s := by
  evaluateScalar op88
  all_goals try rfl

def op89 (s : State) : State :=
  {s with regs := s.regs.write 4 (0), pc := s.pc+4}

theorem op89_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 4) 0 0) s = op89 s := by
  evaluateScalar op89
  all_goals try rfl

def op90 (s : State) : State :=
  {s with regs := s.regs.write 5 (32), pc := s.pc+4}

theorem op90_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 5) 32 0) s = op90 s := by
  evaluateScalar op90
  all_goals try rfl

def op91 (s : State) : State :=
  {s with regs := s.regs.write 6 (s.sp+128), pc := s.pc+4}

theorem op91_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 6) .sp 128 false) s = op91 s := by
  evaluateScalar op91
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op92 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-1216)}

theorem op92_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-1216)) s = op92 s := by
  evaluateScalar op92
  all_goals try rfl

def op93 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.sp+128), pc := s.pc+4}

theorem op93_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) .sp 128 false) s = op93 s := by
  evaluateScalar op93
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op94 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 20+0), pc := s.pc+4}

theorem op94_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 20) 0 false) s = op94 s := by
  evaluateScalar op94
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op95 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-652)}

theorem op95_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-652)) s = op95 s := by
  evaluateScalar op95
  all_goals try rfl

def op96 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.sp+96), pc := s.pc+4}

theorem op96_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) s = op96 s := by
  evaluateScalar op96
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op97 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.pc+4113), pc := s.pc+4}

theorem op97_eq (pr : Program) (s : State) :
    pr.evalInst (.adr false (.gpr 1) 4113) s = op97 s := by
  evaluateScalar op97
  all_goals try rfl

def op98 (s : State) : State :=
  {s with regs := s.regs.write 2 (9), pc := s.pc+4}

theorem op98_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 2) 9 0) s = op98 s := by
  evaluateScalar op98
  all_goals try rfl

def op99 (s : State) : State :=
  {s with regs := s.regs.write 3 (0), pc := s.pc+4}

theorem op99_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 3) 0 0) s = op99 s := by
  evaluateScalar op99
  all_goals try rfl

def op100 (s : State) : State :=
  {s with regs := s.regs.write 4 (0), pc := s.pc+4}

theorem op100_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 4) 0 0) s = op100 s := by
  evaluateScalar op100
  all_goals try rfl

def op101 (s : State) : State :=
  {s with regs := s.regs.write 5 (32), pc := s.pc+4}

theorem op101_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 5) 32 0) s = op101 s := by
  evaluateScalar op101
  all_goals try rfl

def op102 (s : State) : State :=
  {s with regs := s.regs.write 6 (s.sp+128), pc := s.pc+4}

theorem op102_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 6) .sp 128 false) s = op102 s := by
  evaluateScalar op102
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op103 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-1260)}

theorem op103_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-1260)) s = op103 s := by
  evaluateScalar op103
  all_goals try rfl

def op104 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.sp+128), pc := s.pc+4}

theorem op104_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) .sp 128 false) s = op104 s := by
  evaluateScalar op104
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op105 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 20+48), pc := s.pc+4}

theorem op105_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 20) 48 false) s = op105 s := by
  evaluateScalar op105
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

def op106 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-696)}

theorem op106_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-696)) s = op106 s := by
  evaluateScalar op106
  all_goals try rfl

def op107 (s : State) : State :=
  {s with sp := s.sp+288, pc := s.pc+4}

theorem op107_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .sp .sp 288 false) s = op107 s := by
  evaluateScalar op107
  all_goals try rfl
  all_goals simp [BitVec.add_comm]

theorem dec8 (win : Bool) : Arm64.decode (words win)[8]! = some (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 0) .LSL 0) := by
  rw [show (words win)[8]! = 0xaa0003f4 by cases win <;> decide +kernel]
  rfl

theorem dec9 (win : Bool) : Arm64.decode (words win)[9]! = some (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 1) .LSL 0) := by
  rw [show (words win)[9]! = 0xaa0103f3 by cases win <;> decide +kernel]
  rfl

theorem dec10 (win : Bool) : Arm64.decode (words win)[10]! = some (.ldr .W64 .X64 false (.gpr 21) (.Offset (.gpr 19) 0)) := by
  rw [show (words win)[10]! = 0xf9400275 by cases win <;> decide +kernel]
  rfl

theorem dec11 (win : Bool) : Arm64.decode (words win)[11]! = some (.moveWide .W64 .MOVZ (.gpr 10) 20 0) := by
  rw [show (words win)[11]! = 0xd280028a by cases win <;> decide +kernel]
  rfl

theorem dec12 (win : Bool) : Arm64.decode (words win)[12]! = some (.str .X64 (.gpr 10) (.Offset .sp 16)) := by
  rw [show (words win)[12]! = 0xf9000bea by cases win <;> decide +kernel]
  rfl

theorem dec13 (win : Bool) : Arm64.decode (words win)[13]! = some (.moveWide .W64 .MOVZ (.gpr 17) 48 0) := by
  rw [show (words win)[13]! = 0xd2800611 by cases win <;> decide +kernel]
  rfl

theorem dec14 (win : Bool) : Arm64.decode (words win)[14]! = some (.moveWide .W64 .MOVK (.gpr 17) 0 16) := by
  rw [show (words win)[14]! = 0xf2a00011 by cases win <;> decide +kernel]
  rfl

theorem dec15 (win : Bool) : Arm64.decode (words win)[15]! = some (.moveWide .W64 .MOVK (.gpr 17) 0 32) := by
  rw [show (words win)[15]! = 0xf2c00011 by cases win <;> decide +kernel]
  rfl

theorem dec16 (win : Bool) : Arm64.decode (words win)[16]! = some (.moveWide .W64 .MOVK (.gpr 17) 0 48) := by
  rw [show (words win)[16]! = 0xf2e00011 by cases win <;> decide +kernel]
  rfl

theorem dec17 (win : Bool) : Arm64.decode (words win)[17]! = some (.str .X64 (.gpr 17) (.Offset .sp 0)) := by
  rw [show (words win)[17]! = 0xf90003f1 by cases win <;> decide +kernel]
  rfl

theorem dec18 (win : Bool) : Arm64.decode (words win)[18]! = some (.moveWide .W64 .MOVZ (.gpr 17) 24 0) := by
  rw [show (words win)[18]! = 0xd2800311 by cases win <;> decide +kernel]
  rfl

theorem dec19 (win : Bool) : Arm64.decode (words win)[19]! = some (.str .X64 (.gpr 17) (.Offset .sp 8)) := by
  rw [show (words win)[19]! = 0xf90007f1 by cases win <;> decide +kernel]
  rfl

theorem dec20 (win : Bool) : Arm64.decode (words win)[20]! = some (.addSubImm .W64 .ADD (.gpr 0) .sp 24 false) := by
  rw [show (words win)[20]! = 0x910063e0 by cases win <;> decide +kernel]
  rfl

theorem dec21 (win : Bool) : Arm64.decode (words win)[21]! = some (.adr false (.gpr 1) 4388) := by
  rw [show (words win)[21]! = 0x10008921 by cases win <;> decide +kernel]
  rfl

theorem dec22 (win : Bool) : Arm64.decode (words win)[22]! = some (.moveWide .W64 .MOVZ (.gpr 2) 20 0) := by
  rw [show (words win)[22]! = 0xd2800282 by cases win <;> decide +kernel]
  rfl

theorem dec23 (win : Bool) : Arm64.decode (words win)[23]! = some (.str .X64 (.gpr 2) (.Offset .sp 384)) := by
  rw [show (words win)[23]! = 0xf900c3e2 by cases win <;> decide +kernel]
  rfl

theorem dec24 (win : Bool) : Arm64.decode (words win)[24]! = some (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) := by
  rw [show (words win)[24]! = 0x8b020002 by cases win <;> decide +kernel]
  rfl

theorem dec25 (win : Bool) : Arm64.decode (words win)[25]! = some (.str .X64 (.gpr 2) (.Offset .sp 392)) := by
  rw [show (words win)[25]! = 0xf900c7e2 by cases win <;> decide +kernel]
  rfl

theorem dec26 (win : Bool) : Arm64.decode (words win)[26]! = some (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) := by
  rw [show (words win)[26]! = 0xaa010002 by cases win <;> decide +kernel]
  rfl

theorem dec27 (win : Bool) : Arm64.decode (words win)[27]! = some (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) := by
  rw [show (words win)[27]! = 0xf240085f by cases win <;> decide +kernel]
  rfl

theorem dec28 (win : Bool) : Arm64.decode (words win)[28]! = some (.bCond .NE 20) := by
  rw [show (words win)[28]! = 0x540000a1 by cases win <;> decide +kernel]
  rfl

theorem dec29 (win : Bool) : Arm64.decode (words win)[29]! = some (.addSubImm .W64 .ADD (.gpr 2) .sp 384 false) := by
  rw [show (words win)[29]! = 0x910603e2 by cases win <;> decide +kernel]
  rfl

theorem dec30 (win : Bool) : Arm64.decode (words win)[30]! = some (.bl (-3496)) := by
  rw [show (words win)[30]! = 0x97fffc96 by cases win <;> decide +kernel]
  rfl

theorem dec31 (win : Bool) : Arm64.decode (words win)[31]! = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 392)) := by
  rw [show (words win)[31]! = 0xf940c7e0 by cases win <;> decide +kernel]
  rfl

theorem dec32 (win : Bool) : Arm64.decode (words win)[32]! = some (.b 52) := by
  rw [show (words win)[32]! = 0x1400000d by cases win <;> decide +kernel]
  rfl

theorem dec45 (win : Bool) : Arm64.decode (words win)[45]! = some (.str .X64 (.gpr 21) (.Offset .sp 64)) := by
  rw [show (words win)[45]! = 0xf90023f5 by cases win <;> decide +kernel]
  rfl

theorem dec46 (win : Bool) : Arm64.decode (words win)[46]! = some (.moveWide .W64 .MOVZ (.gpr 17) 48 0) := by
  rw [show (words win)[46]! = 0xd2800611 by cases win <;> decide +kernel]
  rfl

theorem dec47 (win : Bool) : Arm64.decode (words win)[47]! = some (.moveWide .W64 .MOVK (.gpr 17) 0 16) := by
  rw [show (words win)[47]! = 0xf2a00011 by cases win <;> decide +kernel]
  rfl

theorem dec48 (win : Bool) : Arm64.decode (words win)[48]! = some (.moveWide .W64 .MOVK (.gpr 17) 0 32) := by
  rw [show (words win)[48]! = 0xf2c00011 by cases win <;> decide +kernel]
  rfl

theorem dec49 (win : Bool) : Arm64.decode (words win)[49]! = some (.moveWide .W64 .MOVK (.gpr 17) 0 48) := by
  rw [show (words win)[49]! = 0xf2e00011 by cases win <;> decide +kernel]
  rfl

theorem dec50 (win : Bool) : Arm64.decode (words win)[50]! = some (.str .X64 (.gpr 17) (.Offset .sp 48)) := by
  rw [show (words win)[50]! = 0xf9001bf1 by cases win <;> decide +kernel]
  rfl

theorem dec51 (win : Bool) : Arm64.decode (words win)[51]! = some (.moveWide .W64 .MOVZ (.gpr 17) 24 0) := by
  rw [show (words win)[51]! = 0xd2800311 by cases win <;> decide +kernel]
  rfl

theorem dec52 (win : Bool) : Arm64.decode (words win)[52]! = some (.str .X64 (.gpr 17) (.Offset .sp 56)) := by
  rw [show (words win)[52]! = 0xf9001ff1 by cases win <;> decide +kernel]
  rfl

theorem dec53 (win : Bool) : Arm64.decode (words win)[53]! = some (.addSubImm .W64 .ADD (.gpr 0) .sp 72 false) := by
  rw [show (words win)[53]! = 0x910123e0 by cases win <;> decide +kernel]
  rfl

theorem dec54 (win : Bool) : Arm64.decode (words win)[54]! = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 19) 8 false) := by
  rw [show (words win)[54]! = 0x91002261 by cases win <;> decide +kernel]
  rfl

theorem dec55 (win : Bool) : Arm64.decode (words win)[55]! = some (.logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 21) .LSL 0) := by
  rw [show (words win)[55]! = 0xaa1503e2 by cases win <;> decide +kernel]
  rfl

theorem dec56 (win : Bool) : Arm64.decode (words win)[56]! = some (.str .X64 (.gpr 2) (.Offset .sp 384)) := by
  rw [show (words win)[56]! = 0xf900c3e2 by cases win <;> decide +kernel]
  rfl

theorem dec57 (win : Bool) : Arm64.decode (words win)[57]! = some (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) := by
  rw [show (words win)[57]! = 0x8b020002 by cases win <;> decide +kernel]
  rfl

theorem dec58 (win : Bool) : Arm64.decode (words win)[58]! = some (.str .X64 (.gpr 2) (.Offset .sp 392)) := by
  rw [show (words win)[58]! = 0xf900c7e2 by cases win <;> decide +kernel]
  rfl

theorem dec59 (win : Bool) : Arm64.decode (words win)[59]! = some (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) := by
  rw [show (words win)[59]! = 0xaa010002 by cases win <;> decide +kernel]
  rfl

theorem dec60 (win : Bool) : Arm64.decode (words win)[60]! = some (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) := by
  rw [show (words win)[60]! = 0xf240085f by cases win <;> decide +kernel]
  rfl

theorem dec61 (win : Bool) : Arm64.decode (words win)[61]! = some (.bCond .NE 20) := by
  rw [show (words win)[61]! = 0x540000a1 by cases win <;> decide +kernel]
  rfl

theorem dec62 (win : Bool) : Arm64.decode (words win)[62]! = some (.addSubImm .W64 .ADD (.gpr 2) .sp 384 false) := by
  rw [show (words win)[62]! = 0x910603e2 by cases win <;> decide +kernel]
  rfl

theorem dec63 (win : Bool) : Arm64.decode (words win)[63]! = some (.bl (-3628)) := by
  rw [show (words win)[63]! = 0x97fffc75 by cases win <;> decide +kernel]
  rfl

theorem dec64 (win : Bool) : Arm64.decode (words win)[64]! = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 392)) := by
  rw [show (words win)[64]! = 0xf940c7e0 by cases win <;> decide +kernel]
  rfl

theorem dec65 (win : Bool) : Arm64.decode (words win)[65]! = some (.b 52) := by
  rw [show (words win)[65]! = 0x1400000d by cases win <;> decide +kernel]
  rfl

theorem dec78 (win : Bool) : Arm64.decode (words win)[78]! = some (.moveWide .W64 .MOVZ (.gpr 9) 128 0) := by
  rw [show (words win)[78]! = 0xd2801009 by cases win <;> decide +kernel]
  rfl

theorem dec79 (win : Bool) : Arm64.decode (words win)[79]! = some (.str .X64 (.gpr 9) (.Offset .sp 160)) := by
  rw [show (words win)[79]! = 0xf90053e9 by cases win <;> decide +kernel]
  rfl

theorem dec80 (win : Bool) : Arm64.decode (words win)[80]! = some (.addSubImm .W64 .ADD (.gpr 0) .sp 0 false) := by
  rw [show (words win)[80]! = 0x910003e0 by cases win <;> decide +kernel]
  rfl

theorem dec81 (win : Bool) : Arm64.decode (words win)[81]! = some (.addSubImm .W64 .ADD (.gpr 1) .sp 48 false) := by
  rw [show (words win)[81]! = 0x9100c3e1 by cases win <;> decide +kernel]
  rfl

theorem dec82 (win : Bool) : Arm64.decode (words win)[82]! = some (.addSubImm .W64 .ADD (.gpr 2) .sp 160 false) := by
  rw [show (words win)[82]! = 0x910283e2 by cases win <;> decide +kernel]
  rfl

theorem dec83 (win : Bool) : Arm64.decode (words win)[83]! = some (.addSubImm .W64 .ADD (.gpr 3) .sp 96 false) := by
  rw [show (words win)[83]! = 0x910183e3 by cases win <;> decide +kernel]
  rfl

theorem dec84 (win : Bool) : Arm64.decode (words win)[84]! = some (.bl (if win then -34928 else 73424)) := by
  cases win
  · rw [show (words false)[84]! = 0x940047b4 by decide +kernel]
    rfl

  · rw [show (words true)[84]! = 0x97ffdde4 by decide +kernel]
    rfl

theorem dec85 (win : Bool) : Arm64.decode (words win)[85]! = some (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) := by
  rw [show (words win)[85]! = 0x910183e0 by cases win <;> decide +kernel]
  rfl

theorem dec86 (win : Bool) : Arm64.decode (words win)[86]! = some (.adr false (.gpr 1) 4148) := by
  rw [show (words win)[86]! = 0x100081a1 by cases win <;> decide +kernel]
  rfl

theorem dec87 (win : Bool) : Arm64.decode (words win)[87]! = some (.moveWide .W64 .MOVZ (.gpr 2) 9 0) := by
  rw [show (words win)[87]! = 0xd2800122 by cases win <;> decide +kernel]
  rfl

theorem dec88 (win : Bool) : Arm64.decode (words win)[88]! = some (.moveWide .W64 .MOVZ (.gpr 3) 0 0) := by
  rw [show (words win)[88]! = 0xd2800003 by cases win <;> decide +kernel]
  rfl

theorem dec89 (win : Bool) : Arm64.decode (words win)[89]! = some (.moveWide .W64 .MOVZ (.gpr 4) 0 0) := by
  rw [show (words win)[89]! = 0xd2800004 by cases win <;> decide +kernel]
  rfl

theorem dec90 (win : Bool) : Arm64.decode (words win)[90]! = some (.moveWide .W64 .MOVZ (.gpr 5) 32 0) := by
  rw [show (words win)[90]! = 0xd2800405 by cases win <;> decide +kernel]
  rfl

theorem dec91 (win : Bool) : Arm64.decode (words win)[91]! = some (.addSubImm .W64 .ADD (.gpr 6) .sp 128 false) := by
  rw [show (words win)[91]! = 0x910203e6 by cases win <;> decide +kernel]
  rfl

theorem dec92 (win : Bool) : Arm64.decode (words win)[92]! = some (.bl (-1216)) := by
  rw [show (words win)[92]! = 0x97fffed0 by cases win <;> decide +kernel]
  rfl

theorem dec93 (win : Bool) : Arm64.decode (words win)[93]! = some (.addSubImm .W64 .ADD (.gpr 0) .sp 128 false) := by
  rw [show (words win)[93]! = 0x910203e0 by cases win <;> decide +kernel]
  rfl

theorem dec94 (win : Bool) : Arm64.decode (words win)[94]! = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 20) 0 false) := by
  rw [show (words win)[94]! = 0x91000281 by cases win <;> decide +kernel]
  rfl

theorem dec95 (win : Bool) : Arm64.decode (words win)[95]! = some (.bl (-652)) := by
  rw [show (words win)[95]! = 0x97ffff5d by cases win <;> decide +kernel]
  rfl

theorem dec96 (win : Bool) : Arm64.decode (words win)[96]! = some (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) := by
  rw [show (words win)[96]! = 0x910183e0 by cases win <;> decide +kernel]
  rfl

theorem dec97 (win : Bool) : Arm64.decode (words win)[97]! = some (.adr false (.gpr 1) 4113) := by
  rw [show (words win)[97]! = 0x30008081 by cases win <;> decide +kernel]
  rfl

theorem dec98 (win : Bool) : Arm64.decode (words win)[98]! = some (.moveWide .W64 .MOVZ (.gpr 2) 9 0) := by
  rw [show (words win)[98]! = 0xd2800122 by cases win <;> decide +kernel]
  rfl

theorem dec99 (win : Bool) : Arm64.decode (words win)[99]! = some (.moveWide .W64 .MOVZ (.gpr 3) 0 0) := by
  rw [show (words win)[99]! = 0xd2800003 by cases win <;> decide +kernel]
  rfl

theorem dec100 (win : Bool) : Arm64.decode (words win)[100]! = some (.moveWide .W64 .MOVZ (.gpr 4) 0 0) := by
  rw [show (words win)[100]! = 0xd2800004 by cases win <;> decide +kernel]
  rfl

theorem dec101 (win : Bool) : Arm64.decode (words win)[101]! = some (.moveWide .W64 .MOVZ (.gpr 5) 32 0) := by
  rw [show (words win)[101]! = 0xd2800405 by cases win <;> decide +kernel]
  rfl

theorem dec102 (win : Bool) : Arm64.decode (words win)[102]! = some (.addSubImm .W64 .ADD (.gpr 6) .sp 128 false) := by
  rw [show (words win)[102]! = 0x910203e6 by cases win <;> decide +kernel]
  rfl

theorem dec103 (win : Bool) : Arm64.decode (words win)[103]! = some (.bl (-1260)) := by
  rw [show (words win)[103]! = 0x97fffec5 by cases win <;> decide +kernel]
  rfl

theorem dec104 (win : Bool) : Arm64.decode (words win)[104]! = some (.addSubImm .W64 .ADD (.gpr 0) .sp 128 false) := by
  rw [show (words win)[104]! = 0x910203e0 by cases win <;> decide +kernel]
  rfl

theorem dec105 (win : Bool) : Arm64.decode (words win)[105]! = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 20) 48 false) := by
  rw [show (words win)[105]! = 0x9100c281 by cases win <;> decide +kernel]
  rfl

theorem dec106 (win : Bool) : Arm64.decode (words win)[106]! = some (.bl (-696)) := by
  rw [show (words win)[106]! = 0x97ffff52 by cases win <;> decide +kernel]
  rfl

theorem dec107 (win : Bool) : Arm64.decode (words win)[107]! = some (.addSubImm .W64 .ADD .sp .sp 288 false) := by
  rw [show (words win)[107]! = 0x910483ff by cases win <;> decide +kernel]
  rfl

end Quic.InitialDerive.ARM64
