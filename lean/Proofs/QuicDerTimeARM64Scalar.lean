import Proofs.QuicDerTimeARM64Decode

namespace Quic.DerTime.ARM64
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

def opa9b67bfd (s : State) : State :=
  {s with sp := s.sp-160, mem := (s.mem.write64 (s.sp-160) (reg s 29)).write64 (s.sp-160+8) (reg s 30), pc := s.pc+4}

theorem opa9b67bfd_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp-160) 8 = true)
    (h2 : s.mem.canWrite (s.sp-160+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-160))) s = opa9b67bfd s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa9b67bfd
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

def opa9046bf9 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+64) (reg s 25)).write64 (s.sp+64+8) (reg s 26), pc := s.pc+4}

theorem opa9046bf9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+64) 8 = true)
    (h2 : s.mem.canWrite (s.sp+64+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) s = opa9046bf9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa9046bf9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa90573fb (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+80) (reg s 27)).write64 (s.sp+80+8) (reg s 28), pc := s.pc+4}

theorem opa90573fb_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+80) 8 = true)
    (h2 : s.mem.canWrite (s.sp+80+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) s = opa90573fb s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa90573fb
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa0203f8 (s : State) : State :=
  {s with regs := s.regs.write 24 (reg s 2), pc := s.pc+4}

theorem opaa0203f8_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 24) .xzr (.gpr 2) .LSL 0) s = opaa0203f8 s := by
  evaluateScalar opaa0203f8
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9400037 (s : State) : State :=
  {s with regs := s.regs.write 23 (s.mem.read64 (reg s 1+0)), pc := s.pc+4}

theorem opf9400037_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 1+0) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 23) (.Offset (.gpr 1) 0)) s = opf9400037 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400037
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa940a829 (s : State) : State :=
  {s with regs := (s.regs.write 9 (s.mem.read64 (reg s 1+8))).write 10 (s.mem.read64 (reg s 1+8+8)), pc := s.pc+4}

theorem opa940a829_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 1+8) 8 = true)
    (h1 : s.mem.canRead (reg s 1+8+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset (.gpr 1) 8)) s = opa940a829 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opa940a829
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b090013 (s : State) : State :=
  {s with regs := s.regs.write 19 (reg s 0 + reg s 9), pc := s.pc+4}

theorem op8b090013_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 19) (.gpr 0) (.gpr 9) .LSL 0) s = op8b090013 s := by
  evaluateScalar op8b090013
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opcb09014a (s : State) : State :=
  {s with regs := s.regs.write 10 (reg s 10 - reg s 9), pc := s.pc+4}

theorem opcb09014a_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 10) (.gpr 10) (.gpr 9) .LSL 0) s = opcb09014a s := by
  evaluateScalar opcb09014a
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf1005eff (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 23) (~~~23#64) true).2, pc := s.pc+4}

theorem opf1005eff_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 23) 23 false) s = opf1005eff s := by
  evaluateScalar opf1005eff
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op540000e0 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+28} else {s with pc := s.pc+4}

theorem op540000e0_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 28) s = op540000e0 s := by
  evaluateScalar op540000e0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf10062ff (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 23) (~~~24#64) true).2, pc := s.pc+4}

theorem opf10062ff_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 23) 24 false) s = opf10062ff s := by
  evaluateScalar opf10062ff
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op54000ee1 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+476} else {s with pc := s.pc+4}

theorem op54000ee1_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 476) s = op54000ee1 s := by
  evaluateScalar op54000ee1
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf1003d5f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~15#64) true).2, pc := s.pc+4}

theorem opf1003d5f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 10) 15 false) s = opf1003d5f s := by
  evaluateScalar opf1003d5f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op54000ea1 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+468} else {s with pc := s.pc+4}

theorem op54000ea1_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 468) s = op54000ea1 s := by
  evaluateScalar op54000ea1
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd2800094 (s : State) : State :=
  {s with regs := s.regs.write 20 (4), pc := s.pc+4}

theorem opd2800094_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 20) 4 0) s = opd2800094 s := by
  evaluateScalar opd2800094
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op14000004 (s : State) : State :=
  {s with pc := s.pc+16}

theorem op14000004_eq (pr : Program) (s : State) :
    pr.evalInst (.b 16) s = op14000004 s := by
  evaluateScalar op14000004
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf100355f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~13#64) true).2, pc := s.pc+4}

theorem opf100355f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 10) 13 false) s = opf100355f s := by
  evaluateScalar opf100355f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op54000e21 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+452} else {s with pc := s.pc+4}

theorem op54000e21_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 452) s = op54000e21 s := by
  evaluateScalar op54000e21
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd2800054 (s : State) : State :=
  {s with regs := s.regs.write 20 (2), pc := s.pc+4}

theorem opd2800054_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 20) 2 0) s = opd2800054 s := by
  evaluateScalar opd2800054
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b0a0269 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 19 + reg s 10), pc := s.pc+4}

theorem op8b0a0269_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 9) (.gpr 19) (.gpr 10) .LSL 0) s = op8b0a0269 s := by
  evaluateScalar op8b0a0269
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op385ff129 (s : State) : State :=
  {s with regs := s.regs.write 9 ((s.mem.read8 (reg s 9+(-1))).setWidth 64), pc := s.pc+4}

theorem op385ff129_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 9+(-1)) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 9) (.UnscaledOffset (.gpr 9) (-1))) s = op385ff129 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op385ff129
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op7101693f (s : State) : State :=
  {s with pstate := (AddWithCarry32 ((reg s 9).setWidth 32) (~~~90#32) true).2, pc := s.pc+4}

theorem op7101693f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W32 .SUBS .xzr (.gpr 9) 90 false) s = op7101693f s := by
  evaluateScalar op7101693f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op54000d81 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+432} else {s with pc := s.pc+4}

theorem op54000d81_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 432) s = op54000d81 s := by
  evaluateScalar op54000d81
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9101c3f5 (s : State) : State :=
  {s with regs := s.regs.write 21 (s.sp + 112), pc := s.pc+4}

theorem op9101c3f5_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 21) .sp 112 false) s = op9101c3f5 s := by
  evaluateScalar op9101c3f5
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910283f6 (s : State) : State :=
  {s with regs := s.regs.write 22 (s.sp + 160), pc := s.pc+4}

theorem op910283f6_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 22) .sp 160 false) s = op910283f6 s := by
  evaluateScalar op910283f6
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op39400269 (s : State) : State :=
  {s with regs := s.regs.write 9 ((s.mem.read8 (reg s 19+0)).setWidth 64), pc := s.pc+4}

theorem op39400269_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+0) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 19) 0)) s = op39400269 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op39400269
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op3901a3e9 (s : State) : State :=
  {s with mem := s.mem.write8 (s.sp+104) ((reg s 9).setWidth 8), pc := s.pc+4}

theorem op3901a3e9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+104) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 9) (.Offset .sp 104)) s = op3901a3e9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op3901a3e9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op39400669 (s : State) : State :=
  {s with regs := s.regs.write 9 ((s.mem.read8 (reg s 19+1)).setWidth 64), pc := s.pc+4}

theorem op39400669_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+1) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 19) 1)) s = op39400669 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op39400669
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op3901a7e9 (s : State) : State :=
  {s with mem := s.mem.write8 (s.sp+105) ((reg s 9).setWidth 8), pc := s.pc+4}

theorem op3901a7e9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+105) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 9) (.Offset .sp 105)) s = op3901a7e9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op3901a7e9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf100129f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 20) (~~~4#64) true).2, pc := s.pc+4}

theorem opf100129f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 20) 4 false) s = opf100129f s := by
  evaluateScalar opf100129f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op540000a1 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op540000a1_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 20) s = op540000a1 s := by
  evaluateScalar op540000a1
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op39400a69 (s : State) : State :=
  {s with regs := s.regs.write 9 ((s.mem.read8 (reg s 19+2)).setWidth 64), pc := s.pc+4}

theorem op39400a69_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+2) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 19) 2)) s = op39400a69 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op39400a69
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op3901abe9 (s : State) : State :=
  {s with mem := s.mem.write8 (s.sp+106) ((reg s 9).setWidth 8), pc := s.pc+4}

theorem op3901abe9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+106) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 9) (.Offset .sp 106)) s = op3901abe9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op3901abe9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op39400e69 (s : State) : State :=
  {s with regs := s.regs.write 9 ((s.mem.read8 (reg s 19+3)).setWidth 64), pc := s.pc+4}

theorem op39400e69_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+3) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 19) 3)) s = op39400e69 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op39400e69
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op3901afe9 (s : State) : State :=
  {s with mem := s.mem.write8 (s.sp+107) ((reg s 9).setWidth 8), pc := s.pc+4}

theorem op3901afe9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+107) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 9) (.Offset .sp 107)) s = op3901afe9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op3901afe9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf90033f4 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+96) (reg s 20), pc := s.pc+4}

theorem opf90033f4_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+96) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 20) (.Offset .sp 96)) s = opf90033f4 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf90033f4
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9101a3e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.sp + 104), pc := s.pc+4}

theorem op9101a3e0_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) .sp 104 false) s = op9101a3e0 s := by
  evaluateScalar op9101a3e0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910183e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp + 96), pc := s.pc+4}

theorem op910183e1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) s = op910183e1 s := by
  evaluateScalar op910183e1
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa1503e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 21), pc := s.pc+4}

theorem opaa1503e2_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 21) .LSL 0) s = opaa1503e2 s := by
  evaluateScalar opaa1503e2
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffffc5 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-236)}

theorem op97ffffc5_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-236)) s = op97ffffc5 s := by
  evaluateScalar op97ffffc5
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b140273 (s : State) : State :=
  {s with regs := s.regs.write 19 (reg s 19 + reg s 20), pc := s.pc+4}

theorem op8b140273_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 19) (.gpr 19) (.gpr 20) .LSL 0) s = op8b140273 s := by
  evaluateScalar op8b140273
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910022b5 (s : State) : State :=
  {s with regs := s.regs.write 21 (reg s 21 + 8), pc := s.pc+4}

theorem op910022b5_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 21) (.gpr 21) 8 false) s = op910022b5 s := by
  evaluateScalar op910022b5
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opeb1602bf (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 21) (~~~(reg s 22)) true).2, pc := s.pc+4}

theorem opeb1602bf_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 22) .LSL 0) s = opeb1602bf s := by
  evaluateScalar opeb1602bf
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op54fffda1 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-76)} else {s with pc := s.pc+4}

theorem op54fffda1_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE (-76)) s = op54fffda1 s := by
  evaluateScalar op54fffda1
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9403bf4 (s : State) : State :=
  {s with regs := s.regs.write 20 (s.mem.read64 (s.sp+112)), pc := s.pc+4}

theorem opf9403bf4_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+112) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 20) (.Offset .sp 112)) s = opf9403bf4 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf9403bf4
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opb100069f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 20) 1 false).2,pc := s.pc+4}

theorem opb100069f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADDS .xzr (.gpr 20) 1 false) s = opb100069f s := by
  evaluateScalar opb100069f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op54000a60 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+332} else {s with pc := s.pc+4}

theorem op54000a60_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 332) s = op54000a60 s := by
  evaluateScalar op54000a60
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf100ca9f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 20) (~~~50#64) true).2, pc := s.pc+4}

theorem opf100ca9f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 20) 50 false) s = opf100ca9f s := by
  evaluateScalar opf100ca9f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op54000042 (s : State) : State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+8} else {s with pc := s.pc+4}

theorem op54000042_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CS 8) s = op54000042 s := by
  evaluateScalar op54000042
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op91019294 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 20 + 100), pc := s.pc+4}

theorem op91019294_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 20) (.gpr 20) 100 false) s = op91019294 s := by
  evaluateScalar op91019294
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op911db294 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 20 + 1900), pc := s.pc+4}

theorem op911db294_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 20) (.gpr 20) 1900 false) s = op911db294 s := by
  evaluateScalar op911db294
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opb4000994 (s : State) : State :=
  if (reg s 20 == 0#64) then {s with pc := s.pc+304} else {s with pc := s.pc+4}

theorem opb4000994_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 20) 304) s = opb4000994 s := by
  evaluateScalar opb4000994
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa947dbf5 (s : State) : State :=
  {s with regs := (s.regs.write 21 (s.mem.read64 (s.sp+120))).write 22 (s.mem.read64 (s.sp+120+8)), pc := s.pc+4}

theorem opa947dbf5_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+120) 8 = true)
    (h2 : s.mem.canRead (s.sp+120+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 120)) s = opa947dbf5 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa947dbf5
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd10006a9 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 21 - 1), pc := s.pc+4}

theorem opd10006a9_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB (.gpr 9) (.gpr 21) 1 false) s = opd10006a9 s := by
  evaluateScalar opd10006a9
  rw [← BitVec.add_assoc,BitVec.add_comm (1#64 + 18446744073709551614#64)]
  rfl

def opf1002d3f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~11#64) true).2, pc := s.pc+4}

theorem opf1002d3f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 9) 11 false) s = opf1002d3f s := by
  evaluateScalar opf1002d3f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op54000908 (s : State) : State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+288} else {s with pc := s.pc+4}

theorem op54000908_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .HI 288) s = op54000908 s := by
  evaluateScalar op54000908
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opb40008f6 (s : State) : State :=
  if (reg s 22 == 0#64) then {s with pc := s.pc+284} else {s with pc := s.pc+4}

theorem opb40008f6_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 22) 284) s = opb40008f6 s := by
  evaluateScalar opb40008f6
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf1000abf (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 21) (~~~2#64) true).2, pc := s.pc+4}

theorem opf1000abf_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 21) 2 false) s = opf1000abf s := by
  evaluateScalar opf1000abf
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op540000a0 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op540000a0_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 20) s = op540000a0 s := by
  evaluateScalar op540000a0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opca550ea9 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 21 ^^^ (reg s 21 >>> 3)), pc := s.pc+4}

theorem opca550ea9_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .EOR (.gpr 9) (.gpr 21) (.gpr 21) .LSR 3) s = opca550ea9 s := by
  evaluateScalar opca550ea9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op92400129 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 9 &&& 1#64), pc := s.pc+4}

theorem op92400129_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .AND (.gpr 9) (.gpr 9) 1) s = op92400129 s := by
  evaluateScalar op92400129
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op91007929 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 9 + 30), pc := s.pc+4}

theorem op91007929_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 30 false) s = op91007929 s := by
  evaluateScalar op91007929
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op14000009 (s : State) : State :=
  {s with pc := s.pc+36}

theorem op14000009_eq (pr : Program) (s : State) :
    pr.evalInst (.b 36) s = op14000009 s := by
  evaluateScalar op14000009
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd2800c89 (s : State) : State :=
  {s with regs := s.regs.write 9 (100), pc := s.pc+4}

theorem opd2800c89_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 100 0) s = opd2800c89 s := by
  evaluateScalar opd2800c89
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9ac90a8a (s : State) : State :=
  {s with regs := s.regs.write 10 (if reg s 9 == 0 then 0 else reg s 20 / reg s 9), pc := s.pc+4}

theorem op9ac90a8a_eq (pr : Program) (s : State) :
    pr.evalInst (.dataProc2 .W64 .UDIV (.gpr 10) (.gpr 20) (.gpr 9)) s = op9ac90a8a s := by
  evaluateScalar op9ac90a8a
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9b09d14b (s : State) : State :=
  {s with regs := s.regs.write 11 (reg s 20 - reg s 10 * reg s 9), pc := s.pc+4}

theorem op9b09d14b_eq (pr : Program) (s : State) :
    pr.evalInst (.dataProc3 .W64 .MSUB (.gpr 11) (.gpr 10) (.gpr 9) (.gpr 20)) s = op9b09d14b s := by
  evaluateScalar op9b09d14b
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf100017f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 11) (~~~0#64) true).2, pc := s.pc+4}

theorem opf100017f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 11) 0 false) s = opf100017f s := by
  evaluateScalar opf100017f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9a94014a (s : State) : State :=
  {s with regs := s.regs.write 10 (if ConditionHolds .EQ s.pstate then reg s 10 else reg s 20), pc := s.pc+4}

theorem op9a94014a_eq (pr : Program) (s : State) :
    pr.evalInst (.condSelect .W64 .CSEL (.gpr 10) (.gpr 10) (.gpr 20) .EQ) s = op9a94014a s := by
  evaluateScalar op9a94014a
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf240055f (s : State) : State :=
  {s with pstate := {n := (reg s 10 &&& 3#64).msb, z := ((reg s 10 &&& 3#64) == 0), c := false, v := false}, pc := s.pc+4}

theorem opf240055f_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 10) 3) s = opf240055f s := by
  evaluateScalar opf240055f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9a9f17e9 (s : State) : State :=
  {s with regs := s.regs.write 9 (if ConditionHolds .NE s.pstate then 0 else 1), pc := s.pc+4}

theorem op9a9f17e9_eq (pr : Program) (s : State) :
    pr.evalInst (.condSelect .W64 .CSINC (.gpr 9) .xzr .xzr .NE) s = op9a9f17e9 s := by
  evaluateScalar op9a9f17e9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op91007129 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 9 + 28), pc := s.pc+4}

theorem op91007129_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 28 false) s = op91007129 s := by
  evaluateScalar op91007129
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opeb0902df (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 22) (~~~(reg s 9)) true).2, pc := s.pc+4}

theorem opeb0902df_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 9) .LSL 0) s = opeb0902df s := by
  evaluateScalar opeb0902df
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op540006e8 (s : State) : State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+220} else {s with pc := s.pc+4}

theorem op540006e8_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .HI 220) s = op540006e8 s := by
  evaluateScalar op540006e8
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa948abe9 (s : State) : State :=
  {s with regs := (s.regs.write 9 (s.mem.read64 (s.sp+136))).write 10 (s.mem.read64 (s.sp+136+8)), pc := s.pc+4}

theorem opa948abe9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+136) 8 = true)
    (h2 : s.mem.canRead (s.sp+136+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset .sp 136)) s = opa948abe9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa948abe9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9404feb (s : State) : State :=
  {s with regs := s.regs.write 11 (s.mem.read64 (s.sp+152)), pc := s.pc+4}

theorem opf9404feb_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+152) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 11) (.Offset .sp 152)) s = opf9404feb s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf9404feb
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf1005d3f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~23#64) true).2, pc := s.pc+4}

theorem opf1005d3f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 9) 23 false) s = opf1005d3f s := by
  evaluateScalar opf1005d3f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op54000668 (s : State) : State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+204} else {s with pc := s.pc+4}

theorem op54000668_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .HI 204) s = op54000668 s := by
  evaluateScalar op54000668
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf100ed5f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~59#64) true).2, pc := s.pc+4}

theorem opf100ed5f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 10) 59 false) s = opf100ed5f s := by
  evaluateScalar opf100ed5f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op54000628 (s : State) : State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+196} else {s with pc := s.pc+4}

theorem op54000628_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .HI 196) s = op54000628 s := by
  evaluateScalar op54000628
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf100ed7f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 11) (~~~59#64) true).2, pc := s.pc+4}

theorem opf100ed7f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 11) 59 false) s = opf100ed7f s := by
  evaluateScalar opf100ed7f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op540005e8 (s : State) : State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+188} else {s with pc := s.pc+4}

theorem op540005e8_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .HI 188) s = op540005e8 s := by
  evaluateScalar op540005e8
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd281c20c (s : State) : State :=
  {s with regs := s.regs.write 12 (3600), pc := s.pc+4}

theorem opd281c20c_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 12) 3600 0) s = opd281c20c s := by
  evaluateScalar opd281c20c
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9b0c2d37 (s : State) : State :=
  {s with regs := s.regs.write 23 (reg s 11 + reg s 9 * reg s 12), pc := s.pc+4}

theorem op9b0c2d37_eq (pr : Program) (s : State) :
    pr.evalInst (.dataProc3 .W64 .MADD (.gpr 23) (.gpr 9) (.gpr 12) (.gpr 11)) s = op9b0c2d37 s := by
  evaluateScalar op9b0c2d37
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd280078c (s : State) : State :=
  {s with regs := s.regs.write 12 (60), pc := s.pc+4}

theorem opd280078c_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 12) 60 0) s = opd280078c s := by
  evaluateScalar opd280078c
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9b0c5d57 (s : State) : State :=
  {s with regs := s.regs.write 23 (reg s 23 + reg s 10 * reg s 12), pc := s.pc+4}

theorem op9b0c5d57_eq (pr : Program) (s : State) :
    pr.evalInst (.dataProc3 .W64 .MADD (.gpr 23) (.gpr 10) (.gpr 12) (.gpr 23)) s = op9b0c5d57 s := by
  evaluateScalar op9b0c5d57
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9a9f87e9 (s : State) : State :=
  {s with regs := s.regs.write 9 (if ConditionHolds .HI s.pstate then 0 else 1), pc := s.pc+4}

theorem op9a9f87e9_eq (pr : Program) (s : State) :
    pr.evalInst (.condSelect .W64 .CSINC (.gpr 9) .xzr .xzr .HI) s = op9a9f87e9 s := by
  evaluateScalar op9a9f87e9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opcb090294 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 20 - reg s 9), pc := s.pc+4}

theorem opcb090294_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 20) (.gpr 20) (.gpr 9) .LSL 0) s = opcb090294 s := by
  evaluateScalar opcb090294
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd2803209 (s : State) : State :=
  {s with regs := s.regs.write 9 (400), pc := s.pc+4}

theorem opd2803209_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 400 0) s = opd2803209 s := by
  evaluateScalar opd2803209
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910026ac (s : State) : State :=
  {s with regs := s.regs.write 12 (reg s 21 + 9), pc := s.pc+4}

theorem op910026ac_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 12) (.gpr 21) 9 false) s = op910026ac s := by
  evaluateScalar op910026ac
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd280018d (s : State) : State :=
  {s with regs := s.regs.write 13 (12), pc := s.pc+4}

theorem opd280018d_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 13) 12 0) s = opd280018d s := by
  evaluateScalar opd280018d
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9acd098e (s : State) : State :=
  {s with regs := s.regs.write 14 (if reg s 13 == 0 then 0 else reg s 12 / reg s 13), pc := s.pc+4}

theorem op9acd098e_eq (pr : Program) (s : State) :
    pr.evalInst (.dataProc2 .W64 .UDIV (.gpr 14) (.gpr 12) (.gpr 13)) s = op9acd098e s := by
  evaluateScalar op9acd098e
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9b0db1cc (s : State) : State :=
  {s with regs := s.regs.write 12 (reg s 12 - reg s 14 * reg s 13), pc := s.pc+4}

theorem op9b0db1cc_eq (pr : Program) (s : State) :
    pr.evalInst (.dataProc3 .W64 .MSUB (.gpr 12) (.gpr 14) (.gpr 13) (.gpr 12)) s = op9b0db1cc s := by
  evaluateScalar op9b0db1cc
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd280132d (s : State) : State :=
  {s with regs := s.regs.write 13 (153), pc := s.pc+4}

theorem opd280132d_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 13) 153 0) s = opd280132d s := by
  evaluateScalar opd280132d
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9b0d7d8c (s : State) : State :=
  {s with regs := s.regs.write 12 (reg s 12 * reg s 13), pc := s.pc+4}

theorem op9b0d7d8c_eq (pr : Program) (s : State) :
    pr.evalInst (.dataProc3 .W64 .MADD (.gpr 12) (.gpr 12) (.gpr 13) .xzr) s = op9b0d7d8c s := by
  evaluateScalar op9b0d7d8c
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9100098c (s : State) : State :=
  {s with regs := s.regs.write 12 (reg s 12 + 2), pc := s.pc+4}

theorem op9100098c_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 12) (.gpr 12) 2 false) s = op9100098c s := by
  evaluateScalar op9100098c
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd28000ad (s : State) : State :=
  {s with regs := s.regs.write 13 (5), pc := s.pc+4}

theorem opd28000ad_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 13) 5 0) s = opd28000ad s := by
  evaluateScalar opd28000ad
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9acd098c (s : State) : State :=
  {s with regs := s.regs.write 12 (if reg s 13 == 0 then 0 else reg s 12 / reg s 13), pc := s.pc+4}

theorem op9acd098c_eq (pr : Program) (s : State) :
    pr.evalInst (.dataProc2 .W64 .UDIV (.gpr 12) (.gpr 12) (.gpr 13)) s = op9acd098c s := by
  evaluateScalar op9acd098c
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b16018c (s : State) : State :=
  {s with regs := s.regs.write 12 (reg s 12 + reg s 22), pc := s.pc+4}

theorem op8b16018c_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 12) (.gpr 12) (.gpr 22) .LSL 0) s = op8b16018c s := by
  evaluateScalar op8b16018c
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd100058c (s : State) : State :=
  {s with regs := s.regs.write 12 (reg s 12 - 1), pc := s.pc+4}

theorem opd100058c_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB (.gpr 12) (.gpr 12) 1 false) s = opd100058c s := by
  evaluateScalar opd100058c
  rw [← BitVec.add_assoc,BitVec.add_comm (1#64 + 18446744073709551614#64)]
  rfl

def opd2802dad (s : State) : State :=
  {s with regs := s.regs.write 13 (365), pc := s.pc+4}

theorem opd2802dad_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 13) 365 0) s = opd2802dad s := by
  evaluateScalar opd2802dad
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9b0d7d6e (s : State) : State :=
  {s with regs := s.regs.write 14 (reg s 11 * reg s 13), pc := s.pc+4}

theorem op9b0d7d6e_eq (pr : Program) (s : State) :
    pr.evalInst (.dataProc3 .W64 .MADD (.gpr 14) (.gpr 11) (.gpr 13) .xzr) s = op9b0d7d6e s := by
  evaluateScalar op9b0d7d6e
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b4b09ce (s : State) : State :=
  {s with regs := s.regs.write 14 (reg s 14 + BitVec.setWidth 64 (BitVec.setWidth 65 (reg s 11) >>> 2)), pc := s.pc+4}

theorem op8b4b09ce_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 14) (.gpr 14) (.gpr 11) .LSR 2) s = op8b4b09ce s := by
  evaluateScalar op8b4b09ce
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd2800c8d (s : State) : State :=
  {s with regs := s.regs.write 13 (100), pc := s.pc+4}

theorem opd2800c8d_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 13) 100 0) s = opd2800c8d s := by
  evaluateScalar opd2800c8d
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9acd096f (s : State) : State :=
  {s with regs := s.regs.write 15 (if reg s 13 == 0 then 0 else reg s 11 / reg s 13), pc := s.pc+4}

theorem op9acd096f_eq (pr : Program) (s : State) :
    pr.evalInst (.dataProc2 .W64 .UDIV (.gpr 15) (.gpr 11) (.gpr 13)) s = op9acd096f s := by
  evaluateScalar op9acd096f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opcb0f01ce (s : State) : State :=
  {s with regs := s.regs.write 14 (reg s 14 - reg s 15), pc := s.pc+4}

theorem opcb0f01ce_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 14) (.gpr 14) (.gpr 15) .LSL 0) s = opcb0f01ce s := by
  evaluateScalar opcb0f01ce
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b0c01ce (s : State) : State :=
  {s with regs := s.regs.write 14 (reg s 14 + reg s 12), pc := s.pc+4}

theorem op8b0c01ce_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 14) (.gpr 14) (.gpr 12) .LSL 0) s = op8b0c01ce s := by
  evaluateScalar op8b0c01ce
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd287562d (s : State) : State :=
  {s with regs := s.regs.write 13 (15025), pc := s.pc+4}

theorem opd287562d_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 13) 15025 0) s = opd287562d s := by
  evaluateScalar opd287562d
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf2a0004d (s : State) : State :=
  {s with regs := s.regs.write 13 ((reg s 13 &&& ~~~(65535#64 <<< 16)) ||| (2#64 <<< 16)), pc := s.pc+4}

theorem opf2a0004d_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 13) 2 16) s = opf2a0004d s := by
  evaluateScalar opf2a0004d
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf2c0000d (s : State) : State :=
  {s with regs := s.regs.write 13 ((reg s 13 &&& ~~~(65535#64 <<< 32)) ||| (0#64 <<< 32)), pc := s.pc+4}

theorem opf2c0000d_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 13) 0 32) s = opf2c0000d s := by
  evaluateScalar opf2c0000d
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf2e0000d (s : State) : State :=
  {s with regs := s.regs.write 13 ((reg s 13 &&& ~~~(65535#64 <<< 48)) ||| (0#64 <<< 48)), pc := s.pc+4}

theorem opf2e0000d_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 13) 0 48) s = opf2e0000d s := by
  evaluateScalar opf2e0000d
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9b0d7d4f (s : State) : State :=
  {s with regs := s.regs.write 15 (reg s 10 * reg s 13), pc := s.pc+4}

theorem op9b0d7d4f_eq (pr : Program) (s : State) :
    pr.evalInst (.dataProc3 .W64 .MADD (.gpr 15) (.gpr 10) (.gpr 13) .xzr) s = op9b0d7d4f s := by
  evaluateScalar op9b0d7d4f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b0e01ef (s : State) : State :=
  {s with regs := s.regs.write 15 (reg s 15 + reg s 14), pc := s.pc+4}

theorem op8b0e01ef_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 15) (.gpr 15) (.gpr 14) .LSL 0) s = op8b0e01ef s := by
  evaluateScalar op8b0e01ef
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd29f4d8d (s : State) : State :=
  {s with regs := s.regs.write 13 (64108), pc := s.pc+4}

theorem opd29f4d8d_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 13) 64108 0) s = opd29f4d8d s := by
  evaluateScalar opd29f4d8d
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf2a0014d (s : State) : State :=
  {s with regs := s.regs.write 13 ((reg s 13 &&& ~~~(65535#64 <<< 16)) ||| (10#64 <<< 16)), pc := s.pc+4}

theorem opf2a0014d_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 13) 10 16) s = opf2a0014d s := by
  evaluateScalar opf2a0014d
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opcb0d01ef (s : State) : State :=
  {s with regs := s.regs.write 15 (reg s 15 - reg s 13), pc := s.pc+4}

theorem opcb0d01ef_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 15) (.gpr 15) (.gpr 13) .LSL 0) s = opcb0d01ef s := by
  evaluateScalar opcb0d01ef
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd28a300d (s : State) : State :=
  {s with regs := s.regs.write 13 (20864), pc := s.pc+4}

theorem opd28a300d_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 13) 20864 0) s = opd28a300d s := by
  evaluateScalar opd28a300d
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf2a0002d (s : State) : State :=
  {s with regs := s.regs.write 13 ((reg s 13 &&& ~~~(65535#64 <<< 16)) ||| (1#64 <<< 16)), pc := s.pc+4}

theorem opf2a0002d_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 13) 1 16) s = opf2a0002d s := by
  evaluateScalar opf2a0002d
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9b0d5de0 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 23 + reg s 15 * reg s 13), pc := s.pc+4}

theorem op9b0d5de0_eq (pr : Program) (s : State) :
    pr.evalInst (.dataProc3 .W64 .MADD (.gpr 0) (.gpr 15) (.gpr 13) (.gpr 23)) s = op9b0d5de0 s := by
  evaluateScalar op9b0d5de0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd2800029 (s : State) : State :=
  {s with regs := s.regs.write 9 (1), pc := s.pc+4}

theorem opd2800029_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 1 0) s = opd2800029 s := by
  evaluateScalar opd2800029
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op14000003 (s : State) : State :=
  {s with pc := s.pc+12}

theorem op14000003_eq (pr : Program) (s : State) :
    pr.evalInst (.b 12) s = op14000003 s := by
  evaluateScalar op14000003
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd2800009 (s : State) : State :=
  {s with regs := s.regs.write 9 (0), pc := s.pc+4}

theorem opd2800009_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 0 0) s = opd2800009 s := by
  evaluateScalar opd2800009
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd2800000 (s : State) : State :=
  {s with regs := s.regs.write 0 (0), pc := s.pc+4}

theorem opd2800000_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) s = opd2800000 s := by
  evaluateScalar opd2800000
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa9000309 (s : State) : State :=
  {s with mem := (s.mem.write64 (reg s 24) (reg s 9)).write64 (reg s 24+8) (reg s 0), pc := s.pc+4}

theorem opa9000309_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 24) 8 = true)
    (h1 : s.mem.canWrite (reg s 24+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 9) (.gpr 0) (.Offset (.gpr 24) 0)) s = opa9000309 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opa9000309
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa94573fb (s : State) : State :=
  {s with regs := (s.regs.write 27 (s.mem.read64 (s.sp+80))).write 28 (s.mem.read64 (s.sp+80+8)), pc := s.pc+4}

theorem opa94573fb_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+80) 8 = true)
    (h2 : s.mem.canRead (s.sp+80+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) s = opa94573fb s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa94573fb
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa9446bf9 (s : State) : State :=
  {s with regs := (s.regs.write 25 (s.mem.read64 (s.sp+64))).write 26 (s.mem.read64 (s.sp+64+8)), pc := s.pc+4}

theorem opa9446bf9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+64) 8 = true)
    (h2 : s.mem.canRead (s.sp+64+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) s = opa9446bf9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa9446bf9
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

def opa8ca7bfd (s : State) : State :=
  {s with sp := s.sp+160, regs := (s.regs.write 29 (s.mem.read64 (s.sp))).write 30 (s.mem.read64 (s.sp+8)), pc := s.pc+4}

theorem opa8ca7bfd_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp) 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 160)) s = opa8ca7bfd s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa8ca7bfd
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd65f03c0 (s : State) : State :=
  {s with pc := reg s 30}

theorem opd65f03c0_eq (pr : Program) (s : State) :
    pr.evalInst (.ret (.gpr 30)) s = opd65f03c0 s := by
  evaluateScalar opd65f03c0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

end Quic.DerTime.ARM64
