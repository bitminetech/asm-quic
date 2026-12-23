import Proofs.QuicInitialInstallARM64Restore
import Proofs.QuicInitialDeriveAllocation
namespace Quic.InitialInstall.ARM64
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


def op7 (s : State) : State :=
  {s with sp := s.sp-96, pc := s.pc+4}

theorem op7_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB .sp .sp 96 false) s = op7 s := by
  evaluateScalar op7
  all_goals bv_omega

def op8 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 0), pc := s.pc+4}

theorem op8_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 0) .LSL 0) s = op8 s := by
  evaluateScalar op8
  all_goals first | rw [BitVec.add_comm] | rfl

def op9 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.sp+0), pc := s.pc+4}

theorem op9_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) .sp 0 false) s = op9 s := by
  evaluateScalar op9
  all_goals first | rw [BitVec.add_comm] | rfl

def op10 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-48872)}

theorem op10_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-48872)) s = op10 s := by
  evaluateScalar op10
  all_goals first | rw [BitVec.add_comm] | rfl

def op11 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 19+344), pc := s.pc+4}

theorem op11_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 20) (.gpr 19) 344 false) s = op11 s := by
  evaluateScalar op11
  all_goals first | rw [BitVec.add_comm] | rfl

def op12 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+16)), pc := s.pc+4}

theorem op12_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+16) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 16)) s = op12 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op12
  all_goals first | rw [BitVec.add_comm] | rfl

def op13 (s : State) : State :=
  {s with regs := s.regs.write 21 (s.sp+0), pc := s.pc+4}

theorem op13_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 21) .sp 0 false) s = op13 s := by
  evaluateScalar op13
  all_goals first | rw [BitVec.add_comm] | rfl

def op14 (s : State) : State :=
  {s with regs := s.regs.write 22 (s.sp+48), pc := s.pc+4}

theorem op14_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 22) .sp 48 false) s = op14 s := by
  evaluateScalar op14
  all_goals first | rw [BitVec.add_comm] | rfl

def op15 (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~(0)) true).2, pc := s.pc+4}

theorem op15_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 9) 0 false) s = op15 s := by
  evaluateScalar op15
  all_goals first | rw [BitVec.add_comm] | rfl

def op16 (s : State) : State :=
  {s with regs := s.regs.write 1 (if ConditionHolds .EQ s.pstate then reg s 22 else reg s 21), pc := s.pc+4}

theorem op16_eq (pr : Program) (s : State) :
    pr.evalInst (.condSelect .W64 .CSEL (.gpr 1) (.gpr 22) (.gpr 21) .EQ) s = op16 s := by
  evaluateScalar op16
  all_goals first | rw [BitVec.add_comm] | rfl

def op17 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 20+272), pc := s.pc+4}

theorem op17_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) (.gpr 20) 272 false) s = op17 s := by
  evaluateScalar op17
  all_goals first | rw [BitVec.add_comm] | rfl

def op18 (s : State) : State :=
  {s with regs := s.regs.write 2 (48), pc := s.pc+4}

theorem op18_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 2) 48 0) s = op18 s := by
  evaluateScalar op18
  all_goals first | rw [BitVec.add_comm] | rfl

def op19 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+192) (reg s 2), pc := s.pc+4}

theorem op19_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+192) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 2) (.Offset .sp 192)) s = op19 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op19
  all_goals first | rw [BitVec.add_comm] | rfl

def op20 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0+reg s 2), pc := s.pc+4}

theorem op20_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) s = op20 s := by
  evaluateScalar op20
  all_goals first | rw [BitVec.add_comm] | rfl

def op21 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+200) (reg s 2), pc := s.pc+4}

theorem op21_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+200) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 2) (.Offset .sp 200)) s = op21 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op21
  all_goals first | rw [BitVec.add_comm] | rfl

def op22 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0 ||| reg s 1), pc := s.pc+4}

theorem op22_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) s = op22 s := by
  evaluateScalar op22
  all_goals first | rw [BitVec.add_comm] | rfl

def op23 (s : State) : State :=
  {s with pstate := {n := (reg s 2 &&& 7#64).msb, z := ((reg s 2 &&& 7#64) == 0), c := false, v := false}, pc := s.pc+4}

theorem op23_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) s = op23 s := by
  evaluateScalar op23
  all_goals first | rw [BitVec.add_comm] | rfl

def op24 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op24_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 20) s = op24 s := by
  evaluateScalar op24
  all_goals first | rw [BitVec.add_comm] | rfl

def op25 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp+192), pc := s.pc+4}

theorem op25_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 192 false) s = op25 s := by
  evaluateScalar op25
  all_goals first | rw [BitVec.add_comm] | rfl

def op26 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-52312)}

theorem op26_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-52312)) s = op26 s := by
  evaluateScalar op26
  all_goals first | rw [BitVec.add_comm] | rfl

def op27 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+200)), pc := s.pc+4}

theorem op27_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+200) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 200)) s = op27 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op27
  all_goals first | rw [BitVec.add_comm] | rfl

def op28 (s : State) : State :=
  {s with pc := s.pc+52}

theorem op28_eq (pr : Program) (s : State) :
    pr.evalInst (.b 52) s = op28 s := by
  evaluateScalar op28
  all_goals first | rw [BitVec.add_comm] | rfl

def op41 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+16)), pc := s.pc+4}

theorem op41_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+16) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 16)) s = op41 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op41
  all_goals first | rw [BitVec.add_comm] | rfl

def op42 (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~(0)) true).2, pc := s.pc+4}

theorem op42_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 9) 0 false) s = op42 s := by
  evaluateScalar op42
  all_goals first | rw [BitVec.add_comm] | rfl

def op43 (s : State) : State :=
  {s with regs := s.regs.write 1 (if ConditionHolds .EQ s.pstate then reg s 21 else reg s 22), pc := s.pc+4}

theorem op43_eq (pr : Program) (s : State) :
    pr.evalInst (.condSelect .W64 .CSEL (.gpr 1) (.gpr 21) (.gpr 22) .EQ) s = op43 s := by
  evaluateScalar op43
  all_goals first | rw [BitVec.add_comm] | rfl

def op44 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 20+320), pc := s.pc+4}

theorem op44_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) (.gpr 20) 320 false) s = op44 s := by
  evaluateScalar op44
  all_goals first | rw [BitVec.add_comm] | rfl

def op45 (s : State) : State :=
  {s with regs := s.regs.write 2 (48), pc := s.pc+4}

theorem op45_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 2) 48 0) s = op45 s := by
  evaluateScalar op45
  all_goals first | rw [BitVec.add_comm] | rfl

def op46 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+192) (reg s 2), pc := s.pc+4}

theorem op46_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+192) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 2) (.Offset .sp 192)) s = op46 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op46
  all_goals first | rw [BitVec.add_comm] | rfl

def op47 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0+reg s 2), pc := s.pc+4}

theorem op47_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) s = op47 s := by
  evaluateScalar op47
  all_goals first | rw [BitVec.add_comm] | rfl

def op48 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+200) (reg s 2), pc := s.pc+4}

theorem op48_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+200) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 2) (.Offset .sp 200)) s = op48 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op48
  all_goals first | rw [BitVec.add_comm] | rfl

def op49 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0 ||| reg s 1), pc := s.pc+4}

theorem op49_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) s = op49 s := by
  evaluateScalar op49
  all_goals first | rw [BitVec.add_comm] | rfl

def op50 (s : State) : State :=
  {s with pstate := {n := (reg s 2 &&& 7#64).msb, z := ((reg s 2 &&& 7#64) == 0), c := false, v := false}, pc := s.pc+4}

theorem op50_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) s = op50 s := by
  evaluateScalar op50
  all_goals first | rw [BitVec.add_comm] | rfl

def op51 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op51_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 20) s = op51 s := by
  evaluateScalar op51
  all_goals first | rw [BitVec.add_comm] | rfl

def op52 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp+192), pc := s.pc+4}

theorem op52_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 192 false) s = op52 s := by
  evaluateScalar op52
  all_goals first | rw [BitVec.add_comm] | rfl

def op53 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-52420)}

theorem op53_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-52420)) s = op53 s := by
  evaluateScalar op53
  all_goals first | rw [BitVec.add_comm] | rfl

def op54 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+200)), pc := s.pc+4}

theorem op54_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+200) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 200)) s = op54 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op54
  all_goals first | rw [BitVec.add_comm] | rfl

def op55 (s : State) : State :=
  {s with pc := s.pc+52}

theorem op55_eq (pr : Program) (s : State) :
    pr.evalInst (.b 52) s = op55 s := by
  evaluateScalar op55
  all_goals first | rw [BitVec.add_comm] | rfl

def op68 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20)), pc := s.pc+4}

theorem op68_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) s = op68 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op68
  all_goals first | rw [BitVec.add_comm] | rfl

def op69 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 9 ||| 3), pc := s.pc+4}

theorem op69_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ORR (.gpr 9) (.gpr 9) 3) s = op69 s := by
  evaluateScalar op69
  all_goals first | rw [BitVec.add_comm] | rfl

def op70 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 20) (reg s 9), pc := s.pc+4}

theorem op70_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 20) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 20) 0)) s = op70 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op70
  all_goals first | rw [BitVec.add_comm] | rfl

def op71 (s : State) : State :=
  {s with sp := s.sp+96, pc := s.pc+4}

theorem op71_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .sp .sp 96 false) s = op71 s := by
  evaluateScalar op71
  all_goals first | rw [BitVec.add_comm] | rfl

end Quic.InitialInstall.ARM64
