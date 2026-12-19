import Proofs.QuicAckFrameARM64Decode

namespace Quic.AckFrame.ARM64
open Quic.Baseline
open Arm64

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execLogicalImm,execBitfield,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,extendVal,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, *]))

private theorem leftComm (x y z : BitVec 64) : x + (y + z) = y + (x + z) := by ac_rfl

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

def opd100c3ff (s : State) : State :=
  {s with sp := s.sp-48,pc := s.pc+4}

theorem opd100c3ff_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB .sp .sp 48 false) s = opd100c3ff s := by
  evaluateScalar opd100c3ff
  all_goals simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc] <;> simp [BitVec.add_comm]

def opaa0203f3 (s : State) : State :=
  {s with regs := s.regs.write 19 (reg s 2), pc := s.pc+4}

theorem opaa0203f3_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 2) .LSL 0) s = opaa0203f3 s := by
  evaluateScalar opaa0203f3
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa0103f4 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 1), pc := s.pc+4}

theorem opaa0103f4_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0) s = opaa0103f4 s := by
  evaluateScalar opaa0103f4
  all_goals try rfl

def op91014015 (s : State) : State :=
  {s with regs := s.regs.write 21 (reg s 0 + 80), pc := s.pc+4}

theorem op91014015_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 21) (.gpr 0) 80 false) s = op91014015 s := by
  evaluateScalar op91014015
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opaa0303f6 (s : State) : State :=
  {s with regs := s.regs.write 22 (reg s 3), pc := s.pc+4}

theorem opaa0303f6_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 3) .LSL 0) s = opaa0303f6 s := by
  evaluateScalar opaa0303f6
  all_goals try rfl

def opf9400029 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 1)), pc := s.pc+4}

theorem opf9400029_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 1) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 0)) s = opf9400029 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400029
  all_goals try rfl

def opd280940a (s : State) : State :=
  {s with regs := s.regs.write 10 (1184), pc := s.pc+4}

theorem opd280940a_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 10) 1184 0) s = opd280940a s := by
  evaluateScalar opd280940a
  all_goals try rfl

def opcb09014a (s : State) : State :=
  {s with regs := s.regs.write 10 (reg s 10 - reg s 9), pc := s.pc+4}

theorem opcb09014a_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 10) (.gpr 10) (.gpr 9) .LSL 0) s = opcb09014a s := by
  evaluateScalar opcb09014a
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opf100a15f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~(40)) true).2, pc := s.pc+4}

theorem opf100a15f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 10) 40 false) s = opf100a15f s := by
  evaluateScalar opf100a15f
  all_goals try rfl

def op54001223 (s : State) : State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+580} else {s with pc := s.pc+4}

theorem op54001223_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CC 580) s = op54001223 s := by
  evaluateScalar op54001223
  all_goals try rfl

def opf9402417 (s : State) : State :=
  {s with regs := s.regs.write 23 (s.mem.read64 (reg s 0+72)), pc := s.pc+4}

theorem opf9402417_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 0+72) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 23) (.Offset (.gpr 0) 72)) s = opf9402417 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9402417
  all_goals try rfl

def opd10006f7 (s : State) : State :=
  {s with regs := s.regs.write 23 (reg s 23 - 1), pc := s.pc+4}

theorem opd10006f7_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB (.gpr 23) (.gpr 23) 1 false) s = opd10006f7 s := by
  evaluateScalar opd10006f7
  all_goals simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc] <;> simp [BitVec.add_comm]

def opd100814a (s : State) : State :=
  {s with regs := s.regs.write 10 (reg s 10 - 32), pc := s.pc+4}

theorem opd100814a_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB (.gpr 10) (.gpr 10) 32 false) s = opd100814a s := by
  evaluateScalar opd100814a
  all_goals simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc] <;> simp [BitVec.add_comm]

def opd344fd4a (s : State) : State :=
  {s with regs := s.regs.write 10 (reg s 10 >>> 4), pc := s.pc+4}

theorem opd344fd4a_eq (pr : Program) (s : State) :
    pr.evalInst (.bitfield .W64 .UBFM (.gpr 10) (.gpr 10) 4 63) s = opd344fd4a s := by
  evaluateScalar opd344fd4a
  all_goals try rfl

def opeb0a02ff (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 23) (~~~(reg s 10)) true).2, pc := s.pc+4}

theorem opeb0a02ff_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 23) (.gpr 10) .LSL 0) s = opeb0a02ff s := by
  evaluateScalar opeb0a02ff
  all_goals try rfl

def op9a8a92f7 (s : State) : State :=
  {s with regs := s.regs.write 23 (if ConditionHolds .LS s.pstate then reg s 23 else reg s 10), pc := s.pc+4}

theorem op9a8a92f7_eq (pr : Program) (s : State) :
    pr.evalInst (.condSelect .W64 .CSEL (.gpr 23) (.gpr 23) (.gpr 10) .LS) s = op9a8a92f7 s := by
  evaluateScalar op9a8a92f7
  all_goals try rfl

def op8b090260 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 19 + reg s 9), pc := s.pc+4}

theorem op8b090260_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 0) (.gpr 19) (.gpr 9) .LSL 0) s = op8b090260 s := by
  evaluateScalar op8b090260
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op5280004a (s : State) : State :=
  {s with regs := s.regs.write 10 (2), pc := s.pc+4}

theorem op5280004a_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W32 .MOVZ (.gpr 10) 2 0) s = op5280004a s := by
  evaluateScalar op5280004a
  all_goals try rfl

def op3800140a (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 0 + 1), mem := s.mem.write8 (reg s 0) ((reg s 10).setWidth 8), pc := s.pc+4}

theorem op3800140a_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 0) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 10) (.PostIndex (.gpr 0) 1)) s = op3800140a s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op3800140a
  all_goals try rfl

def opf94006a1 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.mem.read64 (reg s 21+8)), pc := s.pc+4}

theorem opf94006a1_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 21+8) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 21) 8)) s = opf94006a1 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf94006a1
  all_goals try rfl

def opf90003e1 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp) (reg s 1), pc := s.pc+4}

theorem opf90003e1_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 1) (.Offset .sp 0)) s = opf90003e1 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf90003e1
  all_goals try rfl

def opd2800102 (s : State) : State :=
  {s with regs := s.regs.write 2 (8), pc := s.pc+4}

theorem opd2800102_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 2) 8 0) s = opd2800102 s := by
  evaluateScalar opd2800102
  all_goals try rfl

def opf90007e2 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+8) (reg s 2), pc := s.pc+4}

theorem opf90007e2_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+8) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 2) (.Offset .sp 8)) s = opf90007e2 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf90007e2
  all_goals try rfl

def opf90013e0 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+32) (reg s 0), pc := s.pc+4}

theorem opf90013e0_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+32) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 0) (.Offset .sp 32)) s = opf90013e0 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf90013e0
  all_goals try rfl

def op910003e0 (s : State) : State :=
  {s with regs := s.regs.write 0 s.sp, pc := s.pc+4}

theorem op910003e0_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) .sp 0 false) s = op910003e0 s := by
  evaluateScalar op910003e0
  all_goals try rfl

def op910023e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp + 8), pc := s.pc+4}

theorem op910023e1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 8 false) s = op910023e1 s := by
  evaluateScalar op910023e1
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op910043e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp + 16), pc := s.pc+4}

theorem op910043e2_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 16 false) s = op910043e2 s := by
  evaluateScalar op910043e2
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op97ffc0f0 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-64576)}

theorem op97ffc0f0_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-64576)) s = op97ffc0f0 s := by
  evaluateScalar op97ffc0f0
  all_goals try rfl

def opb4000040 (s : State) : State :=
  if (reg s 0 == 0#64) then {s with pc := s.pc+8} else {s with pc := s.pc+4}

theorem opb4000040_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 0) 8) s = opb4000040 s := by
  evaluateScalar opb4000040
  all_goals try rfl

def opf94013e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+32)), pc := s.pc+4}

theorem opf94013e0_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 32)) s = opf94013e0 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf94013e0
  all_goals try rfl

def op910063e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp + 24), pc := s.pc+4}

theorem op910063e1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 24 false) s = op910063e1 s := by
  evaluateScalar op910063e1
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opf9400be2 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.mem.read64 (s.sp+16)), pc := s.pc+4}

theorem opf9400be2_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 16)) s = opf9400be2 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf9400be2
  all_goals try rfl

def op8b020003 (s : State) : State :=
  {s with regs := s.regs.write 3 (reg s 0 + reg s 2), pc := s.pc+4}

theorem op8b020003_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 3) (.gpr 0) (.gpr 2) .LSL 0) s = op8b020003 s := by
  evaluateScalar op8b020003
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op38401424 (s : State) : State :=
  {s with regs := (s.regs.write 1 (reg s 1 + 1)).write 4 ((s.mem.read8 (reg s 1)).setWidth 64), pc := s.pc+4}

theorem op38401424_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 1) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 4) (.PostIndex (.gpr 1) 1)) s = op38401424 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op38401424
  all_goals try rfl

def op38001404 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 0 + 1), mem := s.mem.write8 (reg s 0) ((reg s 4).setWidth 8), pc := s.pc+4}

theorem op38001404_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 0) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 4) (.PostIndex (.gpr 0) 1)) s = op38001404 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op38001404
  all_goals try rfl

def opeb03001f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 0) (~~~(reg s 3)) true).2, pc := s.pc+4}

theorem opeb03001f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 0) (.gpr 3) .LSL 0) s = opeb03001f s := by
  evaluateScalar opeb03001f
  all_goals try rfl

def op54ffffa1 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-12)} else {s with pc := s.pc+4}

theorem op54ffffa1_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE (-12)) s = op54ffffa1 s := by
  evaluateScalar op54ffffa1
  all_goals try rfl

def opd2800001 (s : State) : State :=
  {s with regs := s.regs.write 1 (0), pc := s.pc+4}

theorem opd2800001_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 1) 0 0) s = opd2800001 s := by
  evaluateScalar opd2800001
  all_goals try rfl

def opf9400a89 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+16)), pc := s.pc+4}

theorem opf9400a89_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+16) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 16)) s = opf9400a89 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400a89
  all_goals try rfl

def opf100093f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~(2)) true).2, pc := s.pc+4}

theorem opf100093f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 9) 2 false) s = opf100093f s := by
  evaluateScalar opf100093f
  all_goals try rfl

def op54000121 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+36} else {s with pc := s.pc+4}

theorem op54000121_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 36) s = op54000121 s := by
  evaluateScalar op54000121
  all_goals try rfl

def opf9400689 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+8)), pc := s.pc+4}

theorem opf9400689_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+8) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 8)) s = opf9400689 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400689
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf85d02aa (s : State) : State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 21 - 48)), pc := s.pc+4}

theorem opf85d02aa_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 21 - 48) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 10) (.UnscaledOffset (.gpr 21) (-48))) s = opf85d02aa s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf85d02aa
  all_goals try rfl

def opeb0a0121 (s : State) : State :=
  {s with regs := s.regs.write 1 (AddWithCarry64 (reg s 9) (~~~(reg s 10)) true).1, pstate := (AddWithCarry64 (reg s 9) (~~~(reg s 10)) true).2, pc := s.pc+4}

theorem opeb0a0121_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS (.gpr 1) (.gpr 9) (.gpr 10) .LSL 0) s = opeb0a0121 s := by
  evaluateScalar opeb0a0121
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op9a8133e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (if ConditionHolds .CC s.pstate then 0 else reg s 1), pc := s.pc+4}

theorem op9a8133e1_eq (pr : Program) (s : State) :
    pr.evalInst (.condSelect .W64 .CSEL (.gpr 1) .xzr (.gpr 1) .CC) s = op9a8133e1 s := by
  evaluateScalar op9a8133e1
  all_goals try rfl

def opd343fc21 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 1 >>> 3), pc := s.pc+4}

theorem opd343fc21_eq (pr : Program) (s : State) :
    pr.evalInst (.bitfield .W64 .UBFM (.gpr 1) (.gpr 1) 3 63) s = opd343fc21 s := by
  evaluateScalar opd343fc21
  all_goals try rfl

def opb24077e9 (s : State) : State :=
  {s with regs := s.regs.write 9 (1073741823), pc := s.pc+4}

theorem opb24077e9_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ORR (.gpr 9) .xzr 1073741823) s = opb24077e9 s := by
  evaluateScalar opb24077e9
  all_goals try rfl

def opeb09003f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 1) (~~~(reg s 9)) true).2, pc := s.pc+4}

theorem opeb09003f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 1) (.gpr 9) .LSL 0) s = opeb09003f s := by
  evaluateScalar opeb09003f
  all_goals try rfl

def op9a899021 (s : State) : State :=
  {s with regs := s.regs.write 1 (if ConditionHolds .LS s.pstate then reg s 1 else reg s 9), pc := s.pc+4}

theorem op9a899021_eq (pr : Program) (s : State) :
    pr.evalInst (.condSelect .W64 .CSEL (.gpr 1) (.gpr 1) (.gpr 9) .LS) s = op9a899021 s := by
  evaluateScalar op9a899021
  all_goals try rfl

def op97ffc0d2 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-64696)}

theorem op97ffc0d2_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-64696)) s = op97ffc0d2 s := by
  evaluateScalar op97ffc0d2
  all_goals try rfl

def opaa1703e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 23), pc := s.pc+4}

theorem opaa1703e1_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 23) .LSL 0) s = opaa1703e1 s := by
  evaluateScalar opaa1703e1
  all_goals try rfl

def op97ffc0bf (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-64772)}

theorem op97ffc0bf_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-64772)) s = op97ffc0bf s := by
  evaluateScalar op97ffc0bf
  all_goals try rfl

def opa9402aa9 (s : State) : State :=
  {s with regs := (s.regs.write 9 (s.mem.read64 (reg s 21))).write 10 (s.mem.read64 (reg s 21+8)), pc := s.pc+4}

theorem opa9402aa9_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 21) 8 = true)
    (h1 : s.mem.canRead (reg s 21+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset (.gpr 21) 0)) s = opa9402aa9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opa9402aa9
  all_goals try rfl

def opcb090141 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 10 - reg s 9), pc := s.pc+4}

theorem opcb090141_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 1) (.gpr 10) (.gpr 9) .LSL 0) s = opcb090141 s := by
  evaluateScalar opcb090141
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op97ffc0ab (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-64852)}

theorem op97ffc0ab_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-64852)) s = op97ffc0ab s := by
  evaluateScalar op97ffc0ab
  all_goals try rfl

def opb40005b7 (s : State) : State :=
  if (reg s 23 == 0#64) then {s with pc := s.pc+180} else {s with pc := s.pc+4}

theorem opb40005b7_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 23) 180) s = opb40005b7 s := by
  evaluateScalar opb40005b7
  all_goals try rfl

def opf84106a9 (s : State) : State :=
  {s with regs := (s.regs.write 21 (reg s 21 + 16)).write 9 (s.mem.read64 (reg s 21)), pc := s.pc+4}

theorem opf84106a9_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 21) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.PostIndex (.gpr 21) 16)) s = opf84106a9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf84106a9
  all_goals try rfl

def opa9402eaa (s : State) : State :=
  {s with regs := (s.regs.write 10 (s.mem.read64 (reg s 21))).write 11 (s.mem.read64 (reg s 21+8)), pc := s.pc+4}

theorem opa9402eaa_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 21) 8 = true)
    (h1 : s.mem.canRead (reg s 21+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 10) (.gpr 11) (.Offset (.gpr 21) 0)) s = opa9402eaa s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opa9402eaa
  all_goals try rfl

def opcb0b0121 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 9 - reg s 11), pc := s.pc+4}

theorem opcb0b0121_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 1) (.gpr 9) (.gpr 11) .LSL 0) s = opcb0b0121 s := by
  evaluateScalar opcb0b0121
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opd1000821 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 1 - 2), pc := s.pc+4}

theorem opd1000821_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB (.gpr 1) (.gpr 1) 2 false) s = opd1000821 s := by
  evaluateScalar opd1000821
  all_goals simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc] <;> simp [BitVec.add_comm]

def opcb0a0178 (s : State) : State :=
  {s with regs := s.regs.write 24 (reg s 11 - reg s 10), pc := s.pc+4}

theorem opcb0a0178_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 24) (.gpr 11) (.gpr 10) .LSL 0) s = opcb0a0178 s := by
  evaluateScalar opcb0a0178
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op97ffc093 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-64948)}

theorem op97ffc093_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-64948)) s = op97ffc093 s := by
  evaluateScalar op97ffc093
  all_goals try rfl

def opaa1803e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 24), pc := s.pc+4}

theorem opaa1803e1_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 24) .LSL 0) s = opaa1803e1 s := by
  evaluateScalar opaa1803e1
  all_goals try rfl

def op97ffc080 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-65024)}

theorem op97ffc080_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-65024)) s = op97ffc080 s := by
  evaluateScalar op97ffc080
  all_goals try rfl

def op17ffffd4 (s : State) : State :=
  {s with pc := s.pc+(-176)}

theorem op17ffffd4_eq (pr : Program) (s : State) :
    pr.evalInst (.b (-176)) s = op17ffffd4 s := by
  evaluateScalar op17ffffd4
  all_goals try rfl

def opcb130000 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 0 - reg s 19), pc := s.pc+4}

theorem opcb130000_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 0) (.gpr 0) (.gpr 19) .LSL 0) s = opcb130000 s := by
  evaluateScalar opcb130000
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op14000002 (s : State) : State :=
  {s with pc := s.pc+8}

theorem op14000002_eq (pr : Program) (s : State) :
    pr.evalInst (.b 8) s = op14000002 s := by
  evaluateScalar op14000002
  all_goals try rfl

def opd2800000 (s : State) : State :=
  {s with regs := s.regs.write 0 (0), pc := s.pc+4}

theorem opd2800000_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) s = opd2800000 s := by
  evaluateScalar opd2800000
  all_goals try rfl

def opf90002c0 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 22) (reg s 0), pc := s.pc+4}

theorem opf90002c0_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 22) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 0) (.Offset (.gpr 22) 0)) s = opf90002c0 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf90002c0
  all_goals try rfl

def op9100c3ff (s : State) : State :=
  {s with sp := s.sp+48,pc := s.pc+4}

theorem op9100c3ff_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .sp .sp 48 false) s = op9100c3ff s := by
  evaluateScalar op9100c3ff
  all_goals exact BitVec.add_comm _ _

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

end Quic.AckFrame.ARM64
