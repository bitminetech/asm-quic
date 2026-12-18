import Proofs.QuicFrameCloseARM64Decode

namespace Quic.FrameClose.ARM64
open Quic.Baseline
open Arm64

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execLogicalImm,execBitfield,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, *]))

def opa9ba7bfd (s : State) : State :=
  {s with sp := s.sp-96, mem := (s.mem.write64 (s.sp-96) (reg s 29)).write64 (s.sp-96+8) (reg s 30), pc := s.pc+4}

theorem opa9ba7bfd_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp-96) 8 = true)
    (h2 : s.mem.canWrite (s.sp-96+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-96))) s = opa9ba7bfd s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa9ba7bfd
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910003fd (s : State) : State :=
  {s with regs := s.regs.write 29 (s.sp), pc := s.pc+4}

theorem op910003fd_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) s = op910003fd s := by
  evaluateScalar op910003fd
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa90153f3 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+16) (reg s 19)).write64 (s.sp+16+8) (reg s 20), pc := s.pc+4}

theorem opa90153f3_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+16) 8 = true)
    (h2 : s.mem.canWrite (s.sp+16+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) s = opa90153f3 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa90153f3
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa9025bf5 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+32) (reg s 21)).write64 (s.sp+32+8) (reg s 22), pc := s.pc+4}

theorem opa9025bf5_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+32) 8 = true)
    (h2 : s.mem.canWrite (s.sp+32+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) s = opa9025bf5 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa9025bf5
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa90363f7 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+48) (reg s 23)).write64 (s.sp+48+8) (reg s 24), pc := s.pc+4}

theorem opa90363f7_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+48) 8 = true)
    (h2 : s.mem.canWrite (s.sp+48+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) s = opa90363f7 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa90363f7
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa0203f3 (s : State) : State :=
  {s with regs := s.regs.write 19 (reg s 2), pc := s.pc+4}

theorem opaa0203f3_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 2) .LSL 0) s = opaa0203f3 s := by
  evaluateScalar opaa0203f3
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa0303f4 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 3), pc := s.pc+4}

theorem opaa0303f4_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 3) .LSL 0) s = opaa0303f4 s := by
  evaluateScalar opaa0303f4
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa0103f5 (s : State) : State :=
  {s with regs := s.regs.write 21 (reg s 1), pc := s.pc+4}

theorem opaa0103f5_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 1) .LSL 0) s = opaa0103f5 s := by
  evaluateScalar opaa0103f5
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910103e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp + 64), pc := s.pc+4}

theorem op910103e2_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 64 false) s = op910103e2 s := by
  evaluateScalar op910103e2
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97fffe8b (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-1492)}

theorem op97fffe8b_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-1492)) s = op97fffe8b s := by
  evaluateScalar op97fffe8b
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opb5000260 (s : State) : State :=
  if ((reg s 0 == 0#64) != true) then {s with pc := s.pc+76} else {s with pc := s.pc+4}

theorem opb5000260_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 true (.gpr 0) 76) s = opb5000260 s := by
  evaluateScalar opb5000260
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf94006a9 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 21+8)), pc := s.pc+4}

theorem opf94006a9_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 21+8) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 21) 8)) s = opf94006a9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf94006a9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9402fea (s : State) : State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (s.sp+88)), pc := s.pc+4}

theorem opf9402fea_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+88) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 10) (.Offset .sp 88)) s = opf9402fea s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf9402fea
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opcb0a0129 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 9 - reg s 10), pc := s.pc+4}

theorem opcb0a0129_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) s = opcb0a0129 s := by
  evaluateScalar opcb0a0129
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9402bea (s : State) : State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (s.sp+80)), pc := s.pc+4}

theorem opf9402bea_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+80) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 10) (.Offset .sp 80)) s = opf9402bea s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf9402bea
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opeb0a013f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~(reg s 10)) true).2, pc := s.pc+4}

theorem opeb0a013f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0) s = opeb0a013f s := by
  evaluateScalar opeb0a013f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op54000183 (s : State) : State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+48} else {s with pc := s.pc+4}

theorem op54000183_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CC 48) s = op54000183 s := by
  evaluateScalar op54000183
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd2800049 (s : State) : State :=
  {s with regs := s.regs.write 9 (2), pc := s.pc+4}

theorem opd2800049_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 2 0) s = opd2800049 s := by
  evaluateScalar opd2800049
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9002e69 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 19+88) (reg s 9), pc := s.pc+4}

theorem opf9002e69_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 19+88) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 19) 88)) s = opf9002e69 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9002e69
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa1303e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 19), pc := s.pc+4}

theorem opaa1303e0_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0) s = opaa1303e0 s := by
  evaluateScalar opaa1303e0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa1403e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 20), pc := s.pc+4}

theorem opaa1403e1_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 20) .LSL 0) s = opaa1403e1 s := by
  evaluateScalar opaa1403e1
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9400aa9 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 21+16)), pc := s.pc+4}

theorem opf9400aa9_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 21+16) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 21) 16)) s = opf9400aa9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400aa9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf100713f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~28#64) true).2, pc := s.pc+4}

theorem opf100713f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 9) 28 false) s = opf100713f s := by
  evaluateScalar opf100713f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op54000040 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+8} else {s with pc := s.pc+4}

theorem op54000040_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 8) s = op54000040 s := by
  evaluateScalar op54000040
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910123e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp + 72), pc := s.pc+4}

theorem op910123e2_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 72 false) s = op910123e2 s := by
  evaluateScalar op910123e2
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffeb72 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-21048)}

theorem op97ffeb72_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-21048)) s = op97ffeb72 s := by
  evaluateScalar op97ffeb72
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op14000002 (s : State) : State :=
  {s with pc := s.pc+8}

theorem op14000002_eq (pr : Program) (s : State) :
    pr.evalInst (.b 8) s = op14000002 s := by
  evaluateScalar op14000002
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd2800040 (s : State) : State :=
  {s with regs := s.regs.write 0 (2), pc := s.pc+4}

theorem opd2800040_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 2 0) s = opd2800040 s := by
  evaluateScalar opd2800040
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa94363f7 (s : State) : State :=
  {s with regs := (s.regs.write 23 (s.mem.read64 (s.sp+48))).write 24 (s.mem.read64 (s.sp+48+8)), pc := s.pc+4}

theorem opa94363f7_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+48) 8 = true)
    (h2 : s.mem.canRead (s.sp+48+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) s = opa94363f7 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa94363f7
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa9425bf5 (s : State) : State :=
  {s with regs := (s.regs.write 21 (s.mem.read64 (s.sp+32))).write 22 (s.mem.read64 (s.sp+32+8)), pc := s.pc+4}

theorem opa9425bf5_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true)
    (h2 : s.mem.canRead (s.sp+32+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) s = opa9425bf5 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa9425bf5
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa94153f3 (s : State) : State :=
  {s with regs := (s.regs.write 19 (s.mem.read64 (s.sp+16))).write 20 (s.mem.read64 (s.sp+16+8)), pc := s.pc+4}

theorem opa94153f3_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true)
    (h2 : s.mem.canRead (s.sp+16+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) s = opa94153f3 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa94153f3
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa8c67bfd (s : State) : State :=
  {s with sp := s.sp+96, regs := (s.regs.write 29 (s.mem.read64 (s.sp))).write 30 (s.mem.read64 (s.sp+8)), pc := s.pc+4}

theorem opa8c67bfd_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp) 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 96)) s = opa8c67bfd s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa8c67bfd
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd65f03c0 (s : State) : State :=
  {s with pc := reg s 30}

theorem opd65f03c0_eq (pr : Program) (s : State) :
    pr.evalInst (.ret (.gpr 30)) s = opd65f03c0 s := by
  evaluateScalar opd65f03c0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

end Quic.FrameClose.ARM64
