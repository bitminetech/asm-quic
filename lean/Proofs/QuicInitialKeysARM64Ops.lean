import Proofs.QuicInitialKeysARM64Restore
import Proofs.QuicInitialDeriveAllocation
namespace Quic.InitialKeys.ARM64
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
  all_goals try rfl

def op8 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 1), pc := s.pc+4}

theorem op8_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0) s = op8 s := by
  evaluateScalar op8
  all_goals try rfl

def op9 (s : State) : State :=
  {s with regs := s.regs.write 21 (s.mem.read64 (reg s 19)), pc := s.pc+4}

theorem op9_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 21) (.Offset (.gpr 19) 0)) s = op9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op9
  all_goals try rfl

def op10 (s : State) : State :=
  {s with regs := s.regs.write 0 (2), pc := s.pc+4}

theorem op10_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 2 0) s = op10 s := by
  evaluateScalar op10
  all_goals try rfl

def op11 (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 21) (~~~(20)) true).2, pc := s.pc+4}

theorem op11_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 21) 20 false) s = op11 s := by
  evaluateScalar op11
  all_goals try rfl

def op12 (s : State) : State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op12_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .HI 20) s = op12 s := by
  evaluateScalar op12
  all_goals try rfl

def op13 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 20), pc := s.pc+4}

theorem op13_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) s = op13 s := by
  evaluateScalar op13
  all_goals try rfl

def op14 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 19), pc := s.pc+4}

theorem op14_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 19) .LSL 0) s = op14 s := by
  evaluateScalar op14
  all_goals try rfl

def op15 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+36}

theorem op15_eq (pr : Program) (s : State) :
    pr.evalInst (.bl 36) s = op15 s := by
  evaluateScalar op15
  all_goals try rfl

def op16 (s : State) : State :=
  {s with regs := s.regs.write 0 (0), pc := s.pc+4}

theorem op16_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) s = op16 s := by
  evaluateScalar op16
  all_goals try rfl

end Quic.InitialKeys.ARM64
