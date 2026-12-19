import Proofs.QuicTPWriteARM64Decode

namespace Quic.TPWrite.ARM64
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

def opd10103ff (s : State) : State :=
  {s with sp := s.sp-64, pc := s.pc+4}

theorem opd10103ff_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB .sp .sp 64 false) s = opd10103ff s := by
  evaluateScalar opd10103ff
  all_goals simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc] <;> simp [BitVec.add_comm]

def opaa0003f4 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 0), pc := s.pc+4}

theorem opaa0003f4_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 0) .LSL 0) s = opaa0003f4 s := by
  evaluateScalar opaa0003f4
  all_goals try rfl

def opaa0103f3 (s : State) : State :=
  {s with regs := s.regs.write 19 (reg s 1), pc := s.pc+4}

theorem opaa0103f3_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 1) .LSL 0) s = opaa0103f3 s := by
  evaluateScalar opaa0103f3
  all_goals try rfl

def opaa0203f5 (s : State) : State :=
  {s with regs := s.regs.write 21 (reg s 2), pc := s.pc+4}

theorem opaa0203f5_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 2) .LSL 0) s = opaa0203f5 s := by
  evaluateScalar opaa0203f5
  all_goals try rfl

def op91002040 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 2 + 8), pc := s.pc+4}

theorem op91002040_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) (.gpr 2) 8 false) s = op91002040 s := by
  evaluateScalar op91002040
  all_goals simp [BitVec.add_comm]

def opd2800229 (s : State) : State :=
  {s with regs := s.regs.write 9 (17), pc := s.pc+4}

theorem opd2800229_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 17 0) s = opd2800229 s := by
  evaluateScalar opd2800229
  all_goals try rfl

def opf9000be9 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+16) (reg s 9), pc := s.pc+4}

theorem opf9000be9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+16) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset .sp 16)) s = opf9000be9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf9000be9
  all_goals try rfl

def opd2800021 (s : State) : State :=
  {s with regs := s.regs.write 1 (1), pc := s.pc+4}

theorem opd2800021_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 1) 1 0) s = opd2800021 s := by
  evaluateScalar opd2800021
  all_goals try rfl

def opf9402a82 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.mem.read64 (reg s 20+80)), pc := s.pc+4}

theorem opf9402a82_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+80) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 20) 80)) s = opf9402a82 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9402a82
  all_goals try rfl

def opf9000fe0 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+24) (reg s 0), pc := s.pc+4}

theorem opf9000fe0_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+24) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 0) (.Offset .sp 24)) s = opf9000fe0 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf9000fe0
  all_goals try rfl

def opa9000be1 (s : State) : State :=
  {s with mem := (s.mem.write64 s.sp (reg s 1)).write64 (s.sp+8) (reg s 2), pc := s.pc+4}

theorem opa9000be1_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite s.sp 8 = true)
    (h2 : s.mem.canWrite (s.sp+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 1) (.gpr 2) (.Offset .sp 0)) s = opa9000be1 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa9000be1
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

def op910083e3 (s : State) : State :=
  {s with regs := s.regs.write 3 (s.sp + 32), pc := s.pc+4}

theorem op910083e3_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 3) .sp 32 false) s = op910083e3 s := by
  evaluateScalar op910083e3
  all_goals simp [BitVec.add_comm]

def op97ffff88 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-480)}

theorem op97ffff88_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-480)) s = op97ffff88 s := by
  evaluateScalar op97ffff88
  all_goals try rfl

def opb4000040 (s : State) : State :=
  if (reg s 0 == 0#64) then {s with pc := s.pc+8} else {s with pc := s.pc+4}

theorem opb4000040_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 0) 8) s = opb4000040 s := by
  evaluateScalar opb4000040
  all_goals try rfl

def opf9400fe0 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+24)), pc := s.pc+4}

theorem opf9400fe0_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+24) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 24)) s = opf9400fe0 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf9400fe0
  all_goals try rfl

def op9100a3e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp + 40), pc := s.pc+4}

theorem op9100a3e1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 40 false) s = op9100a3e1 s := by
  evaluateScalar op9100a3e1
  all_goals simp [BitVec.add_comm]

def opf94013e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.mem.read64 (s.sp+32)), pc := s.pc+4}

theorem opf94013e2_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 32)) s = opf94013e2 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf94013e2
  all_goals try rfl

def opb40000a2 (s : State) : State :=
  if (reg s 2 == 0#64) then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem opb40000a2_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 2) 20) s = opb40000a2 s := by
  evaluateScalar opb40000a2
  all_goals try rfl

def op38401423 (s : State) : State :=
  {s with regs := (s.regs.write 1 (reg s 1+1)).write 3 ((s.mem.read8 (reg s 1)).setWidth 64), pc := s.pc+4}

theorem op38401423_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 1) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1)) s = op38401423 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op38401423
  all_goals try rfl

def op38001403 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 0+1), mem := s.mem.write8 (reg s 0) ((reg s 3).setWidth 8), pc := s.pc+4}

theorem op38001403_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 0) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1)) s = op38001403 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op38001403
  all_goals try rfl

def opf1000442 (s : State) : State :=
  {s with regs := s.regs.write 2 (AddWithCarry64 (reg s 2) (~~~1#64) true).1, pstate := (AddWithCarry64 (reg s 2) (~~~1#64) true).2, pc := s.pc+4}

theorem opf1000442_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS (.gpr 2) (.gpr 2) 1 false) s = opf1000442 s := by
  evaluateScalar opf1000442
  all_goals try rfl

def op54ffffa1 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-12)} else {s with pc := s.pc+4}

theorem op54ffffa1_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE (-12)) s = op54ffffa1 s := by
  evaluateScalar op54ffffa1
  all_goals try rfl

def opd2800061 (s : State) : State :=
  {s with regs := s.regs.write 1 (3), pc := s.pc+4}

theorem opd2800061_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 1) 3 0) s = opd2800061 s := by
  evaluateScalar opd2800061
  all_goals try rfl

def opd280b582 (s : State) : State :=
  {s with regs := s.regs.write 2 (1452), pc := s.pc+4}

theorem opd280b582_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 2) 1452 0) s = opd280b582 s := by
  evaluateScalar opd280b582
  all_goals try rfl

def op97ffff75 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-556)}

theorem op97ffff75_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-556)) s = op97ffff75 s := by
  evaluateScalar op97ffff75
  all_goals try rfl

def opd2800081 (s : State) : State :=
  {s with regs := s.regs.write 1 (4), pc := s.pc+4}

theorem opd2800081_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 1) 4 0) s = opd2800081 s := by
  evaluateScalar opd2800081
  all_goals try rfl

def opf9403682 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.mem.read64 (reg s 20+104)), pc := s.pc+4}

theorem opf9403682_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+104) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 20) 104)) s = opf9403682 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9403682
  all_goals try rfl

def op97ffff62 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-632)}

theorem op97ffff62_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-632)) s = op97ffff62 s := by
  evaluateScalar op97ffff62
  all_goals try rfl

def opd28000a1 (s : State) : State :=
  {s with regs := s.regs.write 1 (5), pc := s.pc+4}

theorem opd28000a1_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 1) 5 0) s = opd28000a1 s := by
  evaluateScalar opd28000a1
  all_goals try rfl

def opf9403a82 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.mem.read64 (reg s 20+112)), pc := s.pc+4}

theorem opf9403a82_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+112) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 20) 112)) s = opf9403a82 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9403a82
  all_goals try rfl

def op97ffff4f (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-708)}

theorem op97ffff4f_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-708)) s = op97ffff4f s := by
  evaluateScalar op97ffff4f
  all_goals try rfl

def opd28000c1 (s : State) : State :=
  {s with regs := s.regs.write 1 (6), pc := s.pc+4}

theorem opd28000c1_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 1) 6 0) s = opd28000c1 s := by
  evaluateScalar opd28000c1
  all_goals try rfl

def op97ffff3c (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-784)}

theorem op97ffff3c_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-784)) s = op97ffff3c s := by
  evaluateScalar op97ffff3c
  all_goals try rfl

def opd2800101 (s : State) : State :=
  {s with regs := s.regs.write 1 (8), pc := s.pc+4}

theorem opd2800101_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 1) 8 0) s = opd2800101 s := by
  evaluateScalar opd2800101
  all_goals try rfl

def opf9403e82 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.mem.read64 (reg s 20+120)), pc := s.pc+4}

theorem opf9403e82_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+120) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 20) 120)) s = opf9403e82 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9403e82
  all_goals try rfl

def op97ffff29 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-860)}

theorem op97ffff29_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-860)) s = op97ffff29 s := by
  evaluateScalar op97ffff29
  all_goals try rfl

def op52800189 (s : State) : State :=
  {s with regs := s.regs.write 9 (12), pc := s.pc+4}

theorem op52800189_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W32 .MOVZ (.gpr 9) 12 0) s = op52800189 s := by
  evaluateScalar op52800189
  all_goals try rfl

def op38001409 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 0+1), mem := s.mem.write8 (reg s 0) ((reg s 9).setWidth 8), pc := s.pc+4}

theorem op38001409_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 0) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 9) (.PostIndex (.gpr 0) 1)) s = op38001409 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op38001409
  all_goals try rfl

def op3800141f (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 0+1), mem := s.mem.write8 (reg s 0) (((0 : Address)).setWidth 8), pc := s.pc+4}

theorem op3800141f_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 0) 1 = true) :
    pr.evalInst (.str .B8 .xzr (.PostIndex (.gpr 0) 1)) s = op3800141f s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op3800141f
  all_goals try rfl

def op528001e9 (s : State) : State :=
  {s with regs := s.regs.write 9 (15), pc := s.pc+4}

theorem op528001e9_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W32 .MOVZ (.gpr 9) 15 0) s = op528001e9 s := by
  evaluateScalar op528001e9
  all_goals try rfl

def op52800109 (s : State) : State :=
  {s with regs := s.regs.write 9 (8), pc := s.pc+4}

theorem op52800109_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W32 .MOVZ (.gpr 9) 8 0) s = op52800109 s := by
  evaluateScalar op52800109
  all_goals try rfl

def op91018261 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 19 + 96), pc := s.pc+4}

theorem op91018261_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 19) 96 false) s = op91018261 s := by
  evaluateScalar op91018261
  all_goals simp [BitVec.add_comm]

def opd2800102 (s : State) : State :=
  {s with regs := s.regs.write 2 (8), pc := s.pc+4}

theorem opd2800102_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 2) 8 0) s = opd2800102 s := by
  evaluateScalar opd2800102
  all_goals try rfl

def opf9400a69 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+16)), pc := s.pc+4}

theorem opf9400a69_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+16) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 16)) s = opf9400a69 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400a69
  all_goals try rfl

def opb4000149 (s : State) : State :=
  if (reg s 9 == 0#64) then {s with pc := s.pc+40} else {s with pc := s.pc+4}

theorem opb4000149_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 9) 40) s = opb4000149 s := by
  evaluateScalar opb4000149
  all_goals try rfl

def opf9407662 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.mem.read64 (reg s 19+232)), pc := s.pc+4}

theorem opf9407662_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+232) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 19) 232)) s = opf9407662 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9407662
  all_goals try rfl

def op38001402 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 0+1), mem := s.mem.write8 (reg s 0) ((reg s 2).setWidth 8), pc := s.pc+4}

theorem op38001402_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 0) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 2) (.PostIndex (.gpr 0) 1)) s = op38001402 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op38001402
  all_goals try rfl

def op9103c261 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 19 + 240), pc := s.pc+4}

theorem op9103c261_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 19) 240 false) s = op9103c261 s := by
  evaluateScalar op9103c261
  all_goals simp [BitVec.add_comm]

def opcb150000 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 0 - reg s 21), pc := s.pc+4}

theorem opcb150000_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 0) (.gpr 0) (.gpr 21) .LSL 0) s = opcb150000 s := by
  evaluateScalar opcb150000
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opd1002000 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 0 - 8), pc := s.pc+4}

theorem opd1002000_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB (.gpr 0) (.gpr 0) 8 false) s = opd1002000 s := by
  evaluateScalar opd1002000
  all_goals simp [BitVec.neg_eq_not_add, ← BitVec.add_assoc] <;> simp [BitVec.add_comm]

def opf90002a0 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 21) (reg s 0), pc := s.pc+4}

theorem opf90002a0_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 21) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 0) (.Offset (.gpr 21) 0)) s = opf90002a0 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf90002a0
  all_goals try rfl

def opd2800000 (s : State) : State :=
  {s with regs := s.regs.write 0 (0), pc := s.pc+4}

theorem opd2800000_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) s = opd2800000 s := by
  evaluateScalar opd2800000
  all_goals try rfl

def op910103ff (s : State) : State :=
  {s with sp := s.sp+64, pc := s.pc+4}

theorem op910103ff_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .sp .sp 64 false) s = op910103ff s := by
  evaluateScalar op910103ff
  all_goals simp [BitVec.add_comm]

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

end Quic.TPWrite.ARM64
