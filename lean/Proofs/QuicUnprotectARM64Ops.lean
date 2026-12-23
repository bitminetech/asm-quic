import Proofs.QuicUnprotectARM64Restore
import Proofs.QuicInitialDeriveAllocation
namespace Quic.Unprotect.ARM64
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
  {s with regs := s.regs.write 19 (reg s 0), pc := s.pc+4}

theorem op7_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) s = op7 s := by
  evaluateScalar op7
  all_goals first | rfl | rw [BitVec.add_comm]

def op8 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 1), pc := s.pc+4}

theorem op8_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0) s = op8 s := by
  evaluateScalar op8
  all_goals first | rfl | rw [BitVec.add_comm]

def op9 (s : State) : State :=
  {s with regs := s.regs.write 21 (reg s 2), pc := s.pc+4}

theorem op9_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 2) .LSL 0) s = op9 s := by
  evaluateScalar op9
  all_goals first | rfl | rw [BitVec.add_comm]

def op10 (s : State) : State :=
  {s with regs := s.regs.write 22 (reg s 3), pc := s.pc+4}

theorem op10_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 3) .LSL 0) s = op10 s := by
  evaluateScalar op10
  all_goals first | rfl | rw [BitVec.add_comm]

def op11 (s : State) : State :=
  {s with regs := s.regs.write 24 (reg s 4), pc := s.pc+4}

theorem op11_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 24) .xzr (.gpr 4) .LSL 0) s = op11 s := by
  evaluateScalar op11
  all_goals first | rfl | rw [BitVec.add_comm]

def op12 (s : State) : State :=
  {s with regs := s.regs.write 0 (3), pc := s.pc+4}

theorem op12_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 3 0) s = op12 s := by
  evaluateScalar op12
  all_goals first | rfl | rw [BitVec.add_comm]

def op13 (s : State) : State :=
  {s with regs := s.regs.write 9 ((AddWithCarry64 (reg s 22) (~~~(20)) true).1), pstate := (AddWithCarry64 (reg s 22) (~~~(20)) true).2, pc := s.pc+4}

theorem op13_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS (.gpr 9) (.gpr 22) 20 false) s = op13 s := by
  evaluateScalar op13
  all_goals first | rfl | rw [BitVec.add_comm]

def op14 (s : State) : State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+272} else {s with pc := s.pc+4}

theorem op14_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CC 272) s = op14 s := by
  evaluateScalar op14
  all_goals first | rfl | rw [BitVec.add_comm]

def op15 (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 21) (~~~(reg s 9)) true).2, pc := s.pc+4}

theorem op15_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 9) .LSL 0) s = op15 s := by
  evaluateScalar op15
  all_goals first | rfl | rw [BitVec.add_comm]

def op16 (s : State) : State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+264} else {s with pc := s.pc+4}

theorem op16_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .HI 264) s = op16 s := by
  evaluateScalar op16
  all_goals first | rfl | rw [BitVec.add_comm]

def op17 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 24+3368), pc := s.pc+4}

theorem op17_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) (.gpr 24) 3368 false) s = op17 s := by
  evaluateScalar op17
  all_goals first | rfl | rw [BitVec.add_comm]

def op18 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 20+reg s 21), pc := s.pc+4}

theorem op18_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 1) (.gpr 20) (.gpr 21) .LSL 0) s = op18 s := by
  evaluateScalar op18
  all_goals first | rfl | rw [BitVec.add_comm]

def op19 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 1+4), pc := s.pc+4}

theorem op19_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 1) 4 false) s = op19 s := by
  evaluateScalar op19
  all_goals first | rfl | rw [BitVec.add_comm]

def op20 (s : State) : State :=
  {s with regs := s.regs.write 2 (16), pc := s.pc+4}

theorem op20_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 2) 16 0) s = op20 s := by
  evaluateScalar op20
  all_goals first | rfl | rw [BitVec.add_comm]

def op21 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+96) (reg s 2), pc := s.pc+4}

theorem op21_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+96) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 2) (.Offset .sp 96)) s = op21 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op21
  all_goals first | rfl | rw [BitVec.add_comm]

def op22 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0+reg s 2), pc := s.pc+4}

theorem op22_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) s = op22 s := by
  evaluateScalar op22
  all_goals first | rfl | rw [BitVec.add_comm]

def op23 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+104) (reg s 2), pc := s.pc+4}

theorem op23_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+104) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 2) (.Offset .sp 104)) s = op23 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op23
  all_goals first | rfl | rw [BitVec.add_comm]

def op24 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 0 ||| reg s 1), pc := s.pc+4}

theorem op24_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) s = op24 s := by
  evaluateScalar op24
  all_goals first | rfl | rw [BitVec.add_comm]

def op25 (s : State) : State :=
  {s with pstate := {n := (reg s 2 &&& 7#64).msb, z := ((reg s 2 &&& 7#64) == 0), c := false, v := false}, pc := s.pc+4}

theorem op25_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) s = op25 s := by
  evaluateScalar op25
  all_goals first | rfl | rw [BitVec.add_comm]

def op26 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op26_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 20) s = op26 s := by
  evaluateScalar op26
  all_goals first | rfl | rw [BitVec.add_comm]

def op27 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp+96), pc := s.pc+4}

theorem op27_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 96 false) s = op27 s := by
  evaluateScalar op27
  all_goals first | rfl | rw [BitVec.add_comm]

def op28 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-5184)}

theorem op28_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-5184)) s = op28 s := by
  evaluateScalar op28
  all_goals first | rfl | rw [BitVec.add_comm]

def op29 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+104)), pc := s.pc+4}

theorem op29_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+104) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 104)) s = op29 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op29
  all_goals first | rfl | rw [BitVec.add_comm]

def op30 (s : State) : State :=
  {s with pc := s.pc+52}

theorem op30_eq (pr : Program) (s : State) :
    pr.evalInst (.b 52) s = op30 s := by
  evaluateScalar op30
  all_goals first | rfl | rw [BitVec.add_comm]

def op31 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.mem.read64 (s.sp+96)), pc := s.pc+4}

theorem op31_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+96) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 96)) s = op31 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op31
  all_goals first | rfl | rw [BitVec.add_comm]

def op43 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 19+32), pc := s.pc+4}

theorem op43_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) (.gpr 19) 32 false) s = op43 s := by
  evaluateScalar op43
  all_goals first | rfl | rw [BitVec.add_comm]

def op44 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 24+3368), pc := s.pc+4}

theorem op44_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 24) 3368 false) s = op44 s := by
  evaluateScalar op44
  all_goals first | rfl | rw [BitVec.add_comm]

def op45 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 24+3384), pc := s.pc+4}

theorem op45_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) (.gpr 24) 3384 false) s = op45 s := by
  evaluateScalar op45
  all_goals first | rfl | rw [BitVec.add_comm]

def op46 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-1368)}

theorem op46_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-1368)) s = op46 s := by
  evaluateScalar op46
  all_goals first | rfl | rw [BitVec.add_comm]

def op47 (s : State) : State :=
  if reg s 0 != 0 then {s with pc := s.pc+140} else {s with pc := s.pc+4}

theorem op47_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 true (.gpr 0) 140) s = op47 s := by
  evaluateScalar op47
  all_goals first | rfl | rw [BitVec.add_comm]

def op48 (s : State) : State :=
  {s with regs := s.regs.write 9 ((s.mem.read8 (reg s 20)).setWidth 64), pc := s.pc+4}

theorem op48_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 20) 0)) s = op48 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op48
  all_goals first | rfl | rw [BitVec.add_comm]

def op49 (s : State) : State :=
  {s with regs := s.regs.write 10 ((s.mem.read8 (reg s 24+3384)).setWidth 64), pc := s.pc+4}

theorem op49_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 24+3384) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 10) (.Offset (.gpr 24) 3384)) s = op49 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op49
  all_goals first | rfl | rw [BitVec.add_comm]

def op50 (s : State) : State :=
  {s with regs := s.regs.write 9 (((reg s 9 ^^^ reg s 10).setWidth 32).setWidth 64), pc := s.pc+4}

theorem op50_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W32 .EOR (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) s = op50 s := by
  evaluateScalar op50
  all_goals first | rfl | rw [BitVec.add_comm]

def op51 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 9 &&& 3), pc := s.pc+4}

theorem op51_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .AND (.gpr 9) (.gpr 9) 3) s = op51 s := by
  evaluateScalar op51
  all_goals first | rfl | rw [BitVec.add_comm]

def op52 (s : State) : State :=
  {s with regs := s.regs.write 26 (reg s 9+1), pc := s.pc+4}

theorem op52_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 26) (.gpr 9) 1 false) s = op52 s := by
  evaluateScalar op52
  all_goals first | rfl | rw [BitVec.add_comm]

def op53 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 24+3368), pc := s.pc+4}

theorem op53_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) (.gpr 24) 3368 false) s = op53 s := by
  evaluateScalar op53
  all_goals first | rfl | rw [BitVec.add_comm]

def op54 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 0+8), pc := s.pc+4}

theorem op54_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 0) 8 false) s = op54 s := by
  evaluateScalar op54
  all_goals first | rfl | rw [BitVec.add_comm]

def op55 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 24+3384), pc := s.pc+4}

theorem op55_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) (.gpr 24) 3384 false) s = op55 s := by
  evaluateScalar op55
  all_goals first | rfl | rw [BitVec.add_comm]

def op56 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 1) (reg s 26), pc := s.pc+4}

theorem op56_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 1) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 26) (.Offset (.gpr 1) 0)) s = op56 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op56
  all_goals first | rfl | rw [BitVec.add_comm]

def op57 (s : State) : State :=
  {s with regs := s.regs.write 9 ((s.mem.read8 (reg s 20)).setWidth 64), pc := s.pc+4}

theorem op57_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 20) 0)) s = op57 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op57
  all_goals first | rfl | rw [BitVec.add_comm]

def op58 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 0) (reg s 9), pc := s.pc+4}

theorem op58_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 0) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 0) 0)) s = op58 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op58
  all_goals first | rfl | rw [BitVec.add_comm]

def op59 (s : State) : State :=
  {s with regs := s.regs.write 10 (reg s 20+reg s 21), pc := s.pc+4}

theorem op59_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 10) (.gpr 20) (.gpr 21) .LSL 0) s = op59 s := by
  evaluateScalar op59
  all_goals first | rfl | rw [BitVec.add_comm]

def op60 (s : State) : State :=
  {s with regs := s.regs.write 9 ((s.mem.read8 (reg s 10)).setWidth 64), pc := s.pc+4}

theorem op60_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 10) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 10) 0)) s = op60 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op60
  all_goals first | rfl | rw [BitVec.add_comm]

def op61 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 0+1) ((reg s 9).setWidth 8), pc := s.pc+4}

theorem op61_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 0+1) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 9) (.Offset (.gpr 0) 1)) s = op61 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op61
  all_goals first | rfl | rw [BitVec.add_comm]

def op62 (s : State) : State :=
  {s with regs := s.regs.write 9 ((s.mem.read8 (reg s 10+1)).setWidth 64), pc := s.pc+4}

theorem op62_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 10+1) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 10) 1)) s = op62 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op62
  all_goals first | rfl | rw [BitVec.add_comm]

def op63 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 0+2) ((reg s 9).setWidth 8), pc := s.pc+4}

theorem op63_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 0+2) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 9) (.Offset (.gpr 0) 2)) s = op63 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op63
  all_goals first | rfl | rw [BitVec.add_comm]

def op64 (s : State) : State :=
  {s with regs := s.regs.write 9 ((s.mem.read8 (reg s 10+2)).setWidth 64), pc := s.pc+4}

theorem op64_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 10+2) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 10) 2)) s = op64 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op64
  all_goals first | rfl | rw [BitVec.add_comm]

def op65 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 0+3) ((reg s 9).setWidth 8), pc := s.pc+4}

theorem op65_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 0+3) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 9) (.Offset (.gpr 0) 3)) s = op65 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op65
  all_goals first | rfl | rw [BitVec.add_comm]

def op66 (s : State) : State :=
  {s with regs := s.regs.write 9 ((s.mem.read8 (reg s 10+3)).setWidth 64), pc := s.pc+4}

theorem op66_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 10+3) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 10) 3)) s = op66 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op66
  all_goals first | rfl | rw [BitVec.add_comm]

def op67 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 0+4) ((reg s 9).setWidth 8), pc := s.pc+4}

theorem op67_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 0+4) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 9) (.Offset (.gpr 0) 4)) s = op67 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op67
  all_goals first | rfl | rw [BitVec.add_comm]

def op68 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-1120)}

theorem op68_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-1120)) s = op68 s := by
  evaluateScalar op68
  all_goals first | rfl | rw [BitVec.add_comm]

def op69 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 24+3368), pc := s.pc+4}

theorem op69_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 9) (.gpr 24) 3368 false) s = op69 s := by
  evaluateScalar op69
  all_goals first | rfl | rw [BitVec.add_comm]

def op70 (s : State) : State :=
  {s with regs := s.regs.write 10 (reg s 20+reg s 21), pc := s.pc+4}

theorem op70_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 10) (.gpr 20) (.gpr 21) .LSL 0) s = op70 s := by
  evaluateScalar op70
  all_goals first | rfl | rw [BitVec.add_comm]

def op71 (s : State) : State :=
  {s with regs := s.regs.write 11 ((s.mem.read8 (reg s 9+1)).setWidth 64), pc := s.pc+4}

theorem op71_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 9+1) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 11) (.Offset (.gpr 9) 1)) s = op71 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op71
  all_goals first | rfl | rw [BitVec.add_comm]

def op72 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 10) ((reg s 11).setWidth 8), pc := s.pc+4}

theorem op72_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 10) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 11) (.Offset (.gpr 10) 0)) s = op72 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op72
  all_goals first | rfl | rw [BitVec.add_comm]

def op73 (s : State) : State :=
  {s with regs := s.regs.write 11 ((s.mem.read8 (reg s 9+2)).setWidth 64), pc := s.pc+4}

theorem op73_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 9+2) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 11) (.Offset (.gpr 9) 2)) s = op73 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op73
  all_goals first | rfl | rw [BitVec.add_comm]

def op74 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 10+1) ((reg s 11).setWidth 8), pc := s.pc+4}

theorem op74_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 10+1) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 11) (.Offset (.gpr 10) 1)) s = op74 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op74
  all_goals first | rfl | rw [BitVec.add_comm]

def op75 (s : State) : State :=
  {s with regs := s.regs.write 11 ((s.mem.read8 (reg s 9+3)).setWidth 64), pc := s.pc+4}

theorem op75_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 9+3) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 11) (.Offset (.gpr 9) 3)) s = op75 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op75
  all_goals first | rfl | rw [BitVec.add_comm]

def op76 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 10+2) ((reg s 11).setWidth 8), pc := s.pc+4}

theorem op76_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 10+2) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 11) (.Offset (.gpr 10) 2)) s = op76 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op76
  all_goals first | rfl | rw [BitVec.add_comm]

def op77 (s : State) : State :=
  {s with regs := s.regs.write 11 ((s.mem.read8 (reg s 9+4)).setWidth 64), pc := s.pc+4}

theorem op77_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 9+4) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 11) (.Offset (.gpr 9) 4)) s = op77 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op77
  all_goals first | rfl | rw [BitVec.add_comm]

def op78 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 10+3) ((reg s 11).setWidth 8), pc := s.pc+4}

theorem op78_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 10+3) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 11) (.Offset (.gpr 10) 3)) s = op78 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op78
  all_goals first | rfl | rw [BitVec.add_comm]

def op79 (s : State) : State :=
  {s with regs := s.regs.write 11 ((s.mem.read8 (reg s 9)).setWidth 64), pc := s.pc+4}

theorem op79_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 9) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 11) (.Offset (.gpr 9) 0)) s = op79 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op79
  all_goals first | rfl | rw [BitVec.add_comm]

def op80 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 20) ((reg s 11).setWidth 8), pc := s.pc+4}

theorem op80_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 20) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 11) (.Offset (.gpr 20) 0)) s = op80 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op80
  all_goals first | rfl | rw [BitVec.add_comm]

def op81 (s : State) : State :=
  {s with regs := s.regs.write 0 (0), pc := s.pc+4}

theorem op81_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) s = op81 s := by
  evaluateScalar op81
  all_goals first | rfl | rw [BitVec.add_comm]

end Quic.Unprotect.ARM64
