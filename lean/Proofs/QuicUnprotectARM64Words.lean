import Proofs.QuicUnprotectARM64Copy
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


def op32 (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 2) (~~~8) true).2, pc := s.pc+4}

theorem op32_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false) s = op32 s := by
  evaluateScalar op32
  all_goals try rfl

def op33 (s : State) : State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op33_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CC 20) s = op33 s := by
  evaluateScalar op33
  all_goals try rfl

def op34 (s : State) : State :=
  {s with regs := (s.regs.write 1 (reg s 1+8)).write 3 (s.mem.read64 (reg s 1)), pc := s.pc+4}

theorem op34_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 1) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 3) (.PostIndex (.gpr 1) 8)) s = op34 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op34
  all_goals try rfl

def op35 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 0+8), mem := s.mem.write64 (reg s 0) (reg s 3), pc := s.pc+4}

theorem op35_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 0) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 3) (.PostIndex (.gpr 0) 8)) s = op35 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op35
  all_goals try rfl

def op36 (s : State) : State :=
  {s with regs := s.regs.write 2 ((AddWithCarry64 (reg s 2) (~~~8) true).1), pc := s.pc+4}

theorem op36_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false) s = op36 s := by
  evaluateScalar op36
  all_goals try rfl

def op37 (s : State) : State :=
  {s with pc := s.pc+(-20)}

theorem op37_eq (pr : Program) (s : State) :
    pr.evalInst (.b 18446744073709551596) s = op37 s := by
  evaluateScalar op37
  all_goals try rfl

def op38 (s : State) : State :=
  if reg s 2 == 0 then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op38_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 2) 20) s = op38 s := by
  evaluateScalar op38
  all_goals try rfl

end Quic.Unprotect.ARM64
