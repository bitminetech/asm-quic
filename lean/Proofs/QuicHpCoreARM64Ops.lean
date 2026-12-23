import Proofs.QuicHpCoreARM64Restore
import Proofs.QuicInitialDeriveAllocation
namespace Quic.HpCore.ARM64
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
  {s with regs := s.regs.write 20 (reg s 2), pc := s.pc+4}

theorem op8_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 2) .LSL 0) s = op8 s := by
  evaluateScalar op8
  all_goals first | rw [BitVec.add_comm] | rfl

def op9 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 1+0)), pc := s.pc+4}

theorem op9_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 1+0) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 0)) s = op9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op9
  all_goals first | rw [BitVec.add_comm] | rfl

def op10 (s : State) : State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 1+8)), pc := s.pc+4}

theorem op10_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 1+8) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 1) 8)) s = op10 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op10
  all_goals first | rw [BitVec.add_comm] | rfl

def op11 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+80) (reg s 9)).write64 (s.sp+80+8) (reg s 10), pc := s.pc+4}

theorem op11_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+80) 8 = true)
    (h2 : s.mem.canWrite (s.sp+80+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 80)) s = op11 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op11
  all_goals first | rw [BitVec.add_comm] | rfl

def op12 (s : State) : State :=
  {s with regs := s.regs.write 10 (16), pc := s.pc+4}

theorem op12_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 10) 16 0) s = op12 s := by
  evaluateScalar op12
  all_goals first | rw [BitVec.add_comm] | rfl

def op13 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+16) (reg s 10), pc := s.pc+4}

theorem op13_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+16) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 10) (.Offset .sp 16)) s = op13 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op13
  all_goals first | rw [BitVec.add_comm] | rfl

def op14 (s : State) : State :=
  {s with regs := s.regs.write 17 (40), pc := s.pc+4}

theorem op14_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 17) 40 0) s = op14 s := by
  evaluateScalar op14
  all_goals first | rw [BitVec.add_comm] | rfl

def op15 (s : State) : State :=
  {s with regs := s.regs.write 17 (reg s 17 &&& ~~~(65535#64 <<< 16)), pc := s.pc+4}

theorem op15_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 17) 0 16) s = op15 s := by
  evaluateScalar op15
  all_goals first | rw [BitVec.add_comm] | rfl

def op16 (s : State) : State :=
  {s with regs := s.regs.write 17 (reg s 17 &&& ~~~(65535#64 <<< 32)), pc := s.pc+4}

theorem op16_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 17) 0 32) s = op16 s := by
  evaluateScalar op16
  all_goals first | rw [BitVec.add_comm] | rfl

def op17 (s : State) : State :=
  {s with regs := s.regs.write 17 (reg s 17 &&& ~~~(65535#64 <<< 48)), pc := s.pc+4}

theorem op17_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 17) 0 48) s = op17 s := by
  evaluateScalar op17
  all_goals first | rw [BitVec.add_comm] | rfl

def op18 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+0) (reg s 17), pc := s.pc+4}

theorem op18_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+0) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 17) (.Offset .sp 0)) s = op18 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op18
  all_goals first | rw [BitVec.add_comm] | rfl

def op19 (s : State) : State :=
  {s with regs := s.regs.write 17 (24), pc := s.pc+4}

theorem op19_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 17) 24 0) s = op19 s := by
  evaluateScalar op19
  all_goals first | rw [BitVec.add_comm] | rfl

def op20 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+8) (reg s 17), pc := s.pc+4}

theorem op20_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+8) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 17) (.Offset .sp 8)) s = op20 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op20
  all_goals first | rw [BitVec.add_comm] | rfl

def op21 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+24) (0)).write64 (s.sp+24+8) (0), pc := s.pc+4}

theorem op21_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+24) 8 = true)
    (h2 : s.mem.canWrite (s.sp+24+8) 8 = true) :
    pr.evalInst (.stp .W64 .xzr .xzr (.Offset .sp 24)) s = op21 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op21
  all_goals first | rw [BitVec.add_comm] | rfl

def op22 (s : State) : State :=
  {s with regs := s.regs.write 9 (40), pc := s.pc+4}

theorem op22_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 40 0) s = op22 s := by
  evaluateScalar op22
  all_goals first | rw [BitVec.add_comm] | rfl

def op23 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+40) (reg s 9), pc := s.pc+4}

theorem op23_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+40) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset .sp 40)) s = op23 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op23
  all_goals first | rw [BitVec.add_comm] | rfl

def op24 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp+80), pc := s.pc+4}

theorem op24_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 80 false) s = op24 s := by
  evaluateScalar op24
  all_goals first | rw [BitVec.add_comm] | rfl

def op25 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp+0), pc := s.pc+4}

theorem op25_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 0 false) s = op25 s := by
  evaluateScalar op25
  all_goals first | rw [BitVec.add_comm] | rfl

def op26 (s : State) : State :=
  {s with regs := s.regs.write 3 (s.sp+40), pc := s.pc+4}

theorem op26_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 3) .sp 40 false) s = op26 s := by
  evaluateScalar op26
  all_goals first | rw [BitVec.add_comm] | rfl

def op27 (win : Bool) (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(if win then -34332 else 74020)}

theorem op27_eq (win : Bool) (pr : Program) (s : State) :
    pr.evalInst (.bl (if win then -34332 else 74020)) s = op27 win s := by
  cases win <;> evaluateScalar op27
  all_goals first | rw [BitVec.add_comm] | rfl

def op28 (s : State) : State :=
  if reg s 0 == 0 then {s with pc := s.pc+4} else {s with pc := s.pc+12}

theorem op28_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 true (.gpr 0) 12) s = op28 s := by
  evaluateScalar op28
  all_goals first | rw [BitVec.add_comm] | rfl

def op29 (s : State) : State :=
  {s with regs := (s.regs.write 9 (s.mem.read64 (s.sp+64))).write 10 (s.mem.read64 (s.sp+64+8)), pc := s.pc+4}

theorem op29_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+64) 8 = true)
    (h2 : s.mem.canRead (s.sp+64+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset .sp 64)) s = op29 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op29
  all_goals first | rw [BitVec.add_comm] | rfl

def op30 (s : State) : State :=
  {s with mem := (s.mem.write64 (reg s 20) (reg s 9)).write64 (reg s 20+8) (reg s 10), pc := s.pc+4}

theorem op30_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 20) 8 = true)
    (h1 : s.mem.canWrite (reg s 20+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 9) (.gpr 10) (.Offset (.gpr 20) 0)) s = op30 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op30
  all_goals first | rw [BitVec.add_comm] | rfl

def op31 (s : State) : State :=
  {s with sp := s.sp+96, pc := s.pc+4}

theorem op31_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .sp .sp 96 false) s = op31 s := by
  evaluateScalar op31
  all_goals first | rw [BitVec.add_comm] | rfl

end Quic.HpCore.ARM64
