import Proofs.QuicFrameNewCidARM64Decode

namespace Quic.FrameNewCid.ARM64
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

def opa9b97bfd (s : State) : State :=
  {s with sp := s.sp-112, mem := (s.mem.write64 (s.sp-112) (reg s 29)).write64 (s.sp-112+8) (reg s 30), pc := s.pc+4}

theorem opa9b97bfd_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp-112) 8 = true)
    (h2 : s.mem.canWrite (s.sp-112+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-112))) s = opa9b97bfd s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa9b97bfd
  all_goals try rfl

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

def opaa0003f3 (s : State) : State :=
  {s with regs := s.regs.write 19 (reg s 0), pc := s.pc+4}

theorem opaa0003f3_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) s = opaa0003f3 s := by
  evaluateScalar opaa0003f3
  all_goals try rfl

def opaa0203f4 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 2), pc := s.pc+4}

theorem opaa0203f4_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 2) .LSL 0) s = opaa0203f4 s := by
  evaluateScalar opaa0203f4
  all_goals try rfl

def opaa0303f5 (s : State) : State :=
  {s with regs := s.regs.write 21 (reg s 3), pc := s.pc+4}

theorem opaa0303f5_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 3) .LSL 0) s = opaa0303f5 s := by
  evaluateScalar opaa0303f5
  all_goals try rfl

def opa9402428 (s : State) : State :=
  {s with regs := (s.regs.write 8 (s.mem.read64 (reg s 1))).write 9 (s.mem.read64 (reg s 1+8)), pc := s.pc+4}

theorem opa9402428_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 1) 8 = true)
    (h1 : s.mem.canRead (reg s 1+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 8) (.gpr 9) (.Offset (.gpr 1) 0)) s = opa9402428 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opa9402428
  all_goals try rfl

def opf9400821 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.mem.read64 (reg s 1+16)), pc := s.pc+4}

theorem opf9400821_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 1+16) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 16)) s = opf9400821 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400821
  all_goals try rfl

def opf90023e8 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+64) (reg s 8), pc := s.pc+4}

theorem opf90023e8_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+64) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 8) (.Offset .sp 64)) s = opf90023e8 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf90023e8
  all_goals try rfl

def opaa1403e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 20), pc := s.pc+4}

theorem opaa1403e0_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) s = opaa1403e0 s := by
  evaluateScalar opaa1403e0
  all_goals try rfl

def op910123e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp + 72), pc := s.pc+4}

theorem op910123e2_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 72 false) s = op910123e2 s := by
  evaluateScalar op910123e2
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opd280020a (s : State) : State :=
  {s with regs := s.regs.write 10 (16), pc := s.pc+4}

theorem opd280020a_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 10) 16 0) s = opd280020a s := by
  evaluateScalar opd280020a
  all_goals try rfl

def opeb01013f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~(reg s 1)) true).2, pc := s.pc+4}

theorem opeb01013f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 1) .LSL 0) s = opeb01013f s := by
  evaluateScalar opeb01013f
  all_goals try rfl

def op540010c2 (s : State) : State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+536} else {s with pc := s.pc+4}

theorem op540010c2_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CS 536) s = op540010c2 s := by
  evaluateScalar op540010c2
  all_goals try rfl

def op38696803 (s : State) : State :=
  {s with regs := s.regs.write 3 ((s.mem.read8 (reg s 0+reg s 9)).setWidth 64), pc := s.pc+4}

theorem op38696803_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 0+reg s 9) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 3) (.RegOffset (.gpr 0) (.gpr 9) .UXTX 0)) s = op38696803 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op38696803
  all_goals try rfl

def opd346fc66 (s : State) : State :=
  {s with regs := s.regs.write 6 (reg s 3 >>> 6), pc := s.pc+4}

theorem opd346fc66_eq (pr : Program) (s : State) :
    pr.evalInst (.bitfield .W64 .UBFM (.gpr 6) (.gpr 3) 6 63) s = opd346fc66 s := by
  evaluateScalar opd346fc66
  all_goals try rfl

def opd2800024 (s : State) : State :=
  {s with regs := s.regs.write 4 (1), pc := s.pc+4}

theorem opd2800024_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 4) 1 0) s = opd2800024 s := by
  evaluateScalar opd2800024
  all_goals try rfl

def op9ac62084 (s : State) : State :=
  {s with regs := s.regs.write 4 (reg s 4 <<< ((reg s 6).toNat % 64)), pc := s.pc+4}

theorem op9ac62084_eq (pr : Program) (s : State) :
    pr.evalInst (.dataProc2 .W64 .LSLV (.gpr 4) (.gpr 4) (.gpr 6)) s = op9ac62084 s := by
  evaluateScalar op9ac62084
  all_goals try rfl

def opcb090025 (s : State) : State :=
  {s with regs := s.regs.write 5 (reg s 1 - reg s 9), pc := s.pc+4}

theorem opcb090025_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 5) (.gpr 1) (.gpr 9) .LSL 0) s = opcb090025 s := by
  evaluateScalar opcb090025
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opeb0400bf (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 5) (~~~(reg s 4)) true).2, pc := s.pc+4}

theorem opeb0400bf_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 4) .LSL 0) s = opeb0400bf s := by
  evaluateScalar opeb0400bf
  all_goals try rfl

def op54000fe3 (s : State) : State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+508} else {s with pc := s.pc+4}

theorem op54000fe3_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CC 508) s = op54000fe3 s := by
  evaluateScalar op54000fe3
  all_goals try rfl

def op8b040124 (s : State) : State :=
  {s with regs := s.regs.write 4 (reg s 9 + reg s 4), pc := s.pc+4}

theorem op8b040124_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 4) (.gpr 9) (.gpr 4) .LSL 0) s = op8b040124 s := by
  evaluateScalar op8b040124
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op92401466 (s : State) : State :=
  {s with regs := s.regs.write 6 (reg s 3 &&& 63#64), pc := s.pc+4}

theorem op92401466_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .AND (.gpr 6) (.gpr 3) 63) s = op92401466 s := by
  evaluateScalar op92401466
  all_goals try rfl

def op91000529 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 9 + 1), pc := s.pc+4}

theorem op91000529_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false) s = op91000529 s := by
  evaluateScalar op91000529
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opeb04013f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~(reg s 4)) true).2, pc := s.pc+4}

theorem opeb04013f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 4) .LSL 0) s = opeb04013f s := by
  evaluateScalar opeb04013f
  all_goals try rfl

def op540000a2 (s : State) : State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op540000a2_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CS 20) s = op540000a2 s := by
  evaluateScalar op540000a2
  all_goals try rfl

def opaa062066 (s : State) : State :=
  {s with regs := s.regs.write 6 (reg s 3 ||| (reg s 6 <<< 8)), pc := s.pc+4}

theorem opaa062066_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 6) (.gpr 3) (.gpr 6) .LSL 8) s = opaa062066 s := by
  evaluateScalar opaa062066
  all_goals try rfl

def op17fffffb (s : State) : State :=
  {s with pc := s.pc+(-20)}

theorem op17fffffb_eq (pr : Program) (s : State) :
    pr.evalInst (.b (-20)) s = op17fffffb s := by
  evaluateScalar op17fffffb
  all_goals try rfl

def opf9000046 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 2+0) (reg s 6), pc := s.pc+4}

theorem opf9000046_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 2+0) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 6) (.Offset (.gpr 2) 0)) s = opf9000046 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9000046
  all_goals try rfl

def op91002042 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 2 + 8), pc := s.pc+4}

theorem op91002042_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) (.gpr 2) 8 false) s = op91002042 s := by
  evaluateScalar op91002042
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opd341fd4a (s : State) : State :=
  {s with regs := s.regs.write 10 (reg s 10 >>> 1), pc := s.pc+4}

theorem opd341fd4a_eq (pr : Program) (s : State) :
    pr.evalInst (.bitfield .W64 .UBFM (.gpr 10) (.gpr 10) 1 63) s = opd341fd4a s := by
  evaluateScalar opd341fd4a
  all_goals try rfl

def opf100115f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~(4)) true).2, pc := s.pc+4}

theorem opf100115f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 10) 4 false) s = opf100115f s := by
  evaluateScalar opf100115f
  all_goals try rfl

def op54fffd41 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-88)} else {s with pc := s.pc+4}

theorem op54fffd41_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE (-88)) s = op54fffd41 s := by
  evaluateScalar op54fffd41
  all_goals try rfl

def opf94027f6 (s : State) : State :=
  {s with regs := s.regs.write 22 (s.mem.read64 (s.sp+72)), pc := s.pc+4}

theorem opf94027f6_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+72) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 22) (.Offset .sp 72)) s = opf94027f6 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf94027f6
  all_goals try rfl

def opf94023e8 (s : State) : State :=
  {s with regs := s.regs.write 8 (s.mem.read64 (s.sp+64)), pc := s.pc+4}

theorem opf94023e8_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+64) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 8) (.Offset .sp 64)) s = opf94023e8 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf94023e8
  all_goals try rfl

def op8b080273 (s : State) : State :=
  {s with regs := s.regs.write 19 (reg s 19 + reg s 8), pc := s.pc+4}

theorem op8b080273_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 19) (.gpr 19) (.gpr 8) .LSL 0) s = op8b080273 s := by
  evaluateScalar op8b080273
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opeb0602df (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 22) (~~~(reg s 6)) true).2, pc := s.pc+4}

theorem opeb0602df_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 6) .LSL 0) s = opeb0602df s := by
  evaluateScalar opeb0602df
  all_goals try rfl

def op54000d83 (s : State) : State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+432} else {s with pc := s.pc+4}

theorem op54000d83_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CC 432) s = op54000d83 s := by
  evaluateScalar op54000d83
  all_goals try rfl

def op54000d42 (s : State) : State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+424} else {s with pc := s.pc+4}

theorem op54000d42_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CS 424) s = op54000d42 s := by
  evaluateScalar op54000d42
  all_goals try rfl

def op38696a83 (s : State) : State :=
  {s with regs := s.regs.write 3 ((s.mem.read8 (reg s 20+reg s 9)).setWidth 64), pc := s.pc+4}

theorem op38696a83_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+reg s 9) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 3) (.RegOffset (.gpr 20) (.gpr 9) .UXTX 0)) s = op38696a83 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op38696a83
  all_goals try rfl
  all_goals simp [extendVal, *]
  all_goals intro bad; exact False.elim (Bool.noConfusion (h0.symm.trans bad))

def opb4000ce3 (s : State) : State :=
  if (reg s 3 == 0#64) then {s with pc := s.pc+412} else {s with pc := s.pc+4}

theorem opb4000ce3_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 3) 412) s = opb4000ce3 s := by
  evaluateScalar opb4000ce3
  all_goals try rfl

def opd2800287 (s : State) : State :=
  {s with regs := s.regs.write 7 (20), pc := s.pc+4}

theorem opd2800287_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 7) 20 0) s = opd2800287 s := by
  evaluateScalar opd2800287
  all_goals try rfl

def opeb0300ff (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 7) (~~~(reg s 3)) true).2, pc := s.pc+4}

theorem opeb0300ff_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 3) .LSL 0) s = opeb0300ff s := by
  evaluateScalar opeb0300ff
  all_goals try rfl

def op54000c83 (s : State) : State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+400} else {s with pc := s.pc+4}

theorem op54000c83_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CC 400) s = op54000c83 s := by
  evaluateScalar op54000c83
  all_goals try rfl

def opcb090027 (s : State) : State :=
  {s with regs := s.regs.write 7 (reg s 1 - reg s 9), pc := s.pc+4}

theorem opcb090027_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 7) (.gpr 1) (.gpr 9) .LSL 0) s = opcb090027 s := by
  evaluateScalar opcb090027
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op91004061 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 3 + 16), pc := s.pc+4}

theorem op91004061_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 3) 16 false) s = op91004061 s := by
  evaluateScalar op91004061
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opeb0100ff (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 7) (~~~(reg s 1)) true).2, pc := s.pc+4}

theorem opeb0100ff_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 1) .LSL 0) s = opeb0100ff s := by
  evaluateScalar opeb0100ff
  all_goals try rfl

def op54000c03 (s : State) : State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+384} else {s with pc := s.pc+4}

theorem op54000c03_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CC 384) s = op54000c03 s := by
  evaluateScalar op54000c03
  all_goals try rfl

def op8b090021 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 1 + reg s 9), pc := s.pc+4}

theorem op8b090021_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 1) (.gpr 1) (.gpr 9) .LSL 0) s = op8b090021 s := by
  evaluateScalar op8b090021
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op8b090294 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 20 + reg s 9), pc := s.pc+4}

theorem op8b090294_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 20) (.gpr 20) (.gpr 9) .LSL 0) s = op8b090294 s := by
  evaluateScalar op8b090294
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opf9403667 (s : State) : State :=
  {s with regs := s.regs.write 7 (s.mem.read64 (reg s 19+104)), pc := s.pc+4}

theorem opf9403667_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+104) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 7) (.Offset (.gpr 19) 104)) s = opf9403667 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9403667
  all_goals try rfl

def opb4000ac7 (s : State) : State :=
  if (reg s 7 == 0#64) then {s with pc := s.pc+344} else {s with pc := s.pc+4}

theorem opb4000ac7_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 7) 344) s = opb4000ac7 s := by
  evaluateScalar opb4000ac7
  all_goals try rfl

def opf9407262 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.mem.read64 (reg s 19+224)), pc := s.pc+4}

theorem opf9407262_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+224) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 19) 224)) s = opf9407262 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9407262
  all_goals try rfl

def opf9406e67 (s : State) : State :=
  {s with regs := s.regs.write 7 (s.mem.read64 (reg s 19+216)), pc := s.pc+4}

theorem opf9406e67_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+216) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 7) (.Offset (.gpr 19) 216)) s = opf9406e67 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9406e67
  all_goals try rfl

def opeb0700df (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 6) (~~~(reg s 7)) true).2, pc := s.pc+4}

theorem opeb0700df_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 6) (.gpr 7) .LSL 0) s = opeb0700df s := by
  evaluateScalar opeb0700df
  all_goals try rfl

def op54000042 (s : State) : State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+8} else {s with pc := s.pc+4}

theorem op54000042_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CS 8) s = op54000042 s := by
  evaluateScalar op54000042
  all_goals try rfl

def opaa0703e6 (s : State) : State :=
  {s with regs := s.regs.write 6 (reg s 7), pc := s.pc+4}

theorem opaa0703e6_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 6) .xzr (.gpr 7) .LSL 0) s = opaa0703e6 s := by
  evaluateScalar opaa0703e6
  all_goals try rfl

def opf9404664 (s : State) : State :=
  {s with regs := s.regs.write 4 (s.mem.read64 (reg s 19+136)), pc := s.pc+4}

theorem opf9404664_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+136) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 4) (.Offset (.gpr 19) 136)) s = opf9404664 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9404664
  all_goals try rfl

def opf9406265 (s : State) : State :=
  {s with regs := s.regs.write 5 (s.mem.read64 (reg s 19+192)), pc := s.pc+4}

theorem opf9406265_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+192) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 5) (.Offset (.gpr 19) 192)) s = opf9406265 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9406265
  all_goals try rfl

def op540000e2 (s : State) : State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+28} else {s with pc := s.pc+4}

theorem op540000e2_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CS 28) s = op540000e2 s := by
  evaluateScalar op540000e2
  all_goals try rfl

def opb100045f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 2) 1 false).2,pc := s.pc+4}

theorem opb100045f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADDS .xzr (.gpr 2) 1 false) s = opb100045f s := by
  evaluateScalar opb100045f
  all_goals try rfl

def op54000060 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+12} else {s with pc := s.pc+4}

theorem op54000060_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 12) s = op54000060 s := by
  evaluateScalar op54000060
  all_goals try rfl

def opeb16005f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 2) (~~~(reg s 22)) true).2, pc := s.pc+4}

theorem opeb16005f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 22) .LSL 0) s = opeb16005f s := by
  evaluateScalar opeb16005f
  all_goals try rfl

def op54000961 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+300} else {s with pc := s.pc+4}

theorem op54000961_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 300) s = op54000961 s := by
  evaluateScalar op54000961
  all_goals try rfl

def opaa1603e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 22), pc := s.pc+4}

theorem opaa1603e2_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 22) .LSL 0) s = opaa1603e2 s := by
  evaluateScalar opaa1603e2
  all_goals try rfl

def op14000044 (s : State) : State :=
  {s with pc := s.pc+272}

theorem op14000044_eq (pr : Program) (s : State) :
    pr.evalInst (.b 272) s = op14000044 s := by
  evaluateScalar op14000044
  all_goals try rfl

def opeb06009f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 4) (~~~(reg s 6)) true).2, pc := s.pc+4}

theorem opeb06009f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 4) (.gpr 6) .LSL 0) s = opeb06009f s := by
  evaluateScalar opeb06009f
  all_goals try rfl

def op54000322 (s : State) : State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+100} else {s with pc := s.pc+4}

theorem op54000322_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CS 100) s = op54000322 s := by
  evaluateScalar op54000322
  all_goals try rfl

def opeb0600bf (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 5) (~~~(reg s 6)) true).2, pc := s.pc+4}

theorem opeb0600bf_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 6) .LSL 0) s = opeb0600bf s := by
  evaluateScalar opeb0600bf
  all_goals try rfl

def op540008a3 (s : State) : State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+276} else {s with pc := s.pc+4}

theorem op540008a3_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CC 276) s = op540008a3 s := by
  evaluateScalar op540008a3
  all_goals try rfl

def opeb04005f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 2) (~~~(reg s 4)) true).2, pc := s.pc+4}

theorem opeb04005f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 4) .LSL 0) s = opeb04005f s := by
  evaluateScalar opeb04005f
  all_goals try rfl

def op54000821 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+260} else {s with pc := s.pc+4}

theorem op54000821_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 260) s = op54000821 s := by
  evaluateScalar op54000821
  all_goals try rfl

def opaa0403e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 4), pc := s.pc+4}

theorem opaa0403e2_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 4) .LSL 0) s = opaa0403e2 s := by
  evaluateScalar opaa0403e2
  all_goals try rfl

def opf9402667 (s : State) : State :=
  {s with regs := s.regs.write 7 (s.mem.read64 (reg s 19+72)), pc := s.pc+4}

theorem opf9402667_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+72) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 7) (.Offset (.gpr 19) 72)) s = opf9402667 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9402667
  all_goals try rfl

def opb27000e7 (s : State) : State :=
  {s with regs := s.regs.write 7 (reg s 7 ||| 65536), pc := s.pc+4}

theorem opb27000e7_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ORR (.gpr 7) (.gpr 7) 65536) s = opb27000e7 s := by
  evaluateScalar opb27000e7
  all_goals try rfl

def opf9002667 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 19+72) (reg s 7), pc := s.pc+4}

theorem opf9002667_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 19+72) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 7) (.Offset (.gpr 19) 72)) s = opf9002667 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9002667
  all_goals try rfl

def op9101a268 (s : State) : State :=
  {s with regs := s.regs.write 8 (reg s 19 + 104), pc := s.pc+4}

theorem op9101a268_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 8) (.gpr 19) 104 false) s = op9101a268 s := by
  evaluateScalar op9101a268
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opb10004bf (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 5) 1 false).2,pc := s.pc+4}

theorem opb10004bf_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADDS .xzr (.gpr 5) 1 false) s = opb10004bf s := by
  evaluateScalar opb10004bf
  all_goals try rfl

def op54000400 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+128} else {s with pc := s.pc+4}

theorem op54000400_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 128) s = op54000400 s := by
  evaluateScalar op54000400
  all_goals try rfl

def opa94a2a67 (s : State) : State :=
  {s with regs := (s.regs.write 7 (s.mem.read64 (reg s 19+160))).write 10 (s.mem.read64 (reg s 19+160+8)), pc := s.pc+4}

theorem opa94a2a67_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+160) 8 = true)
    (h1 : s.mem.canRead (reg s 19+160+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 7) (.gpr 10) (.Offset (.gpr 19) 160)) s = opa94a2a67 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opa94a2a67
  all_goals try rfl

def opa9002907 (s : State) : State :=
  {s with mem := (s.mem.write64 (reg s 8) (reg s 7)).write64 (reg s 8+8) (reg s 10), pc := s.pc+4}

theorem opa9002907_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 8) 8 = true)
    (h1 : s.mem.canWrite (reg s 8+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 7) (.gpr 10) (.Offset (.gpr 8) 0)) s = opa9002907 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opa9002907
  all_goals try rfl

def opa94b2a67 (s : State) : State :=
  {s with regs := (s.regs.write 7 (s.mem.read64 (reg s 19+176))).write 10 (s.mem.read64 (reg s 19+176+8)), pc := s.pc+4}

theorem opa94b2a67_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+176) 8 = true)
    (h1 : s.mem.canRead (reg s 19+176+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 7) (.gpr 10) (.Offset (.gpr 19) 176)) s = opa94b2a67 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opa94b2a67
  all_goals try rfl

def opa9012907 (s : State) : State :=
  {s with mem := (s.mem.write64 (reg s 8+16) (reg s 7)).write64 (reg s 8+16+8) (reg s 10), pc := s.pc+4}

theorem opa9012907_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 8+16) 8 = true)
    (h1 : s.mem.canWrite (reg s 8+16+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 7) (.gpr 10) (.Offset (.gpr 8) 16)) s = opa9012907 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opa9012907
  all_goals try rfl

def opa94c2a67 (s : State) : State :=
  {s with regs := (s.regs.write 7 (s.mem.read64 (reg s 19+192))).write 10 (s.mem.read64 (reg s 19+192+8)), pc := s.pc+4}

theorem opa94c2a67_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+192) 8 = true)
    (h1 : s.mem.canRead (reg s 19+192+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 7) (.gpr 10) (.Offset (.gpr 19) 192)) s = opa94c2a67 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opa94c2a67
  all_goals try rfl

def opa9022907 (s : State) : State :=
  {s with mem := (s.mem.write64 (reg s 8+32) (reg s 7)).write64 (reg s 8+32+8) (reg s 10), pc := s.pc+4}

theorem opa9022907_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 8+32) 8 = true)
    (h1 : s.mem.canWrite (reg s 8+32+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 7) (.gpr 10) (.Offset (.gpr 8) 32)) s = opa9022907 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opa9022907
  all_goals try rfl

def opf9406a67 (s : State) : State :=
  {s with regs := s.regs.write 7 (s.mem.read64 (reg s 19+208)), pc := s.pc+4}

theorem opf9406a67_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+208) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 7) (.Offset (.gpr 19) 208)) s = opf9406a67 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9406a67
  all_goals try rfl

def opf9001907 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 8+48) (reg s 7), pc := s.pc+4}

theorem opf9001907_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 8+48) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 7) (.Offset (.gpr 8) 48)) s = opf9001907 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9001907
  all_goals try rfl

def opeb0502df (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 22) (~~~(reg s 5)) true).2, pc := s.pc+4}

theorem opeb0502df_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 5) .LSL 0) s = opeb0502df s := by
  evaluateScalar opeb0502df
  all_goals try rfl

def op54000160 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+44} else {s with pc := s.pc+4}

theorem op54000160_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 44) s = op54000160 s := by
  evaluateScalar op54000160
  all_goals try rfl

def op14000014 (s : State) : State :=
  {s with pc := s.pc+80}

theorem op14000014_eq (pr : Program) (s : State) :
    pr.evalInst (.b 80) s = op14000014 s := by
  evaluateScalar op14000014
  all_goals try rfl

def op54000162 (s : State) : State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+44} else {s with pc := s.pc+4}

theorem op54000162_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CS 44) s = op54000162 s := by
  evaluateScalar op54000162
  all_goals try rfl

def opeb05005f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 2) (~~~(reg s 5)) true).2, pc := s.pc+4}

theorem opeb05005f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 5) .LSL 0) s = opeb05005f s := by
  evaluateScalar opeb05005f
  all_goals try rfl

def op54000521 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+164} else {s with pc := s.pc+4}

theorem op54000521_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 164) s = op54000521 s := by
  evaluateScalar op54000521
  all_goals try rfl

def opaa0503e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 5), pc := s.pc+4}

theorem opaa0503e2_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 5) .LSL 0) s = opaa0503e2 s := by
  evaluateScalar opaa0503e2
  all_goals try rfl

def opeb0402df (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 22) (~~~(reg s 4)) true).2, pc := s.pc+4}

theorem opeb0402df_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 4) .LSL 0) s = opeb0402df s := by
  evaluateScalar opeb0402df
  all_goals try rfl

def op54000161 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+44} else {s with pc := s.pc+4}

theorem op54000161_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 44) s = op54000161 s := by
  evaluateScalar op54000161
  all_goals try rfl

def op92800007 (s : State) : State :=
  {s with regs := s.regs.write 7 (-1), pc := s.pc+4}

theorem op92800007_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVN (.gpr 7) 0 0) s = op92800007 s := by
  evaluateScalar op92800007
  all_goals try rfl

def opf9006267 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 19+192) (reg s 7), pc := s.pc+4}

theorem opf9006267_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 19+192) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 7) (.Offset (.gpr 19) 192)) s = opf9006267 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9006267
  all_goals try rfl

def op1400001e (s : State) : State :=
  {s with pc := s.pc+120}

theorem op1400001e_eq (pr : Program) (s : State) :
    pr.evalInst (.b 120) s = op1400001e s := by
  evaluateScalar op1400001e
  all_goals try rfl

def op54000380 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+112} else {s with pc := s.pc+4}

theorem op54000380_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 112) s = op54000380 s := by
  evaluateScalar op54000380
  all_goals try rfl

def op54000340 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+104} else {s with pc := s.pc+4}

theorem op54000340_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 104) s = op54000340 s := by
  evaluateScalar op54000340
  all_goals try rfl

def op54000040 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+8} else {s with pc := s.pc+4}

theorem op54000040_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 8) s = op54000040 s := by
  evaluateScalar op54000040
  all_goals try rfl

def op1400001c (s : State) : State :=
  {s with pc := s.pc+112}

theorem op1400001c_eq (pr : Program) (s : State) :
    pr.evalInst (.b 112) s = op1400001c s := by
  evaluateScalar op1400001c
  all_goals try rfl

def op91028268 (s : State) : State :=
  {s with regs := s.regs.write 8 (reg s 19 + 160), pc := s.pc+4}

theorem op91028268_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 8) (.gpr 19) 160 false) s = op91028268 s := by
  evaluateScalar op91028268
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opf9000103 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 8) (reg s 3), pc := s.pc+4}

theorem opf9000103_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 8) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 3) (.Offset (.gpr 8) 0)) s = opf9000103 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9000103
  all_goals try rfl

def opf900051f (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 8+8) (0), pc := s.pc+4}

theorem opf900051f_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 8+8) 8 = true) :
    pr.evalInst (.str .X64 .xzr (.Offset (.gpr 8) 8)) s = opf900051f s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf900051f
  all_goals try rfl

def opf900091f (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 8+16) (0), pc := s.pc+4}

theorem opf900091f_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 8+16) 8 = true) :
    pr.evalInst (.str .X64 .xzr (.Offset (.gpr 8) 16)) s = opf900091f s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf900091f
  all_goals try rfl

def opf9000d1f (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 8+24) (0), pc := s.pc+4}

theorem opf9000d1f_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 8+24) 8 = true) :
    pr.evalInst (.str .X64 .xzr (.Offset (.gpr 8) 24)) s = opf9000d1f s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9000d1f
  all_goals try rfl

def opf9001116 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 8+32) (reg s 22), pc := s.pc+4}

theorem opf9001116_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 8+32) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 22) (.Offset (.gpr 8) 32)) s = opf9001116 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9001116
  all_goals try rfl

def op91002108 (s : State) : State :=
  {s with regs := s.regs.write 8 (reg s 8 + 8), pc := s.pc+4}

theorem op91002108_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 8) (.gpr 8) 8 false) s = op91002108 s := by
  evaluateScalar op91002108
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opd2800009 (s : State) : State :=
  {s with regs := s.regs.write 9 (0), pc := s.pc+4}

theorem opd2800009_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 0 0) s = opd2800009 s := by
  evaluateScalar opd2800009
  all_goals try rfl

def op38696a87 (s : State) : State :=
  {s with regs := s.regs.write 7 ((s.mem.read8 (reg s 20+reg s 9)).setWidth 64), pc := s.pc+4}

theorem op38696a87_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+reg s 9) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 7) (.RegOffset (.gpr 20) (.gpr 9) .UXTX 0)) s = op38696a87 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op38696a87
  all_goals try rfl
  all_goals simp [extendVal, *]
  all_goals intro bad; exact False.elim (Bool.noConfusion (h0.symm.trans bad))

def op38296907 (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 8+reg s 9) ((reg s 7).setWidth 8), pc := s.pc+4}

theorem op38296907_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 8+reg s 9) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 7) (.RegOffset (.gpr 8) (.gpr 9) .UXTX 0)) s = op38296907 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op38296907
  all_goals try rfl
  all_goals simp [extendVal, *]
  all_goals intro bad; exact False.elim (Bool.noConfusion (h0.symm.trans bad))

def opeb03013f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~(reg s 3)) true).2, pc := s.pc+4}

theorem opeb03013f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 3) .LSL 0) s = opeb03013f s := by
  evaluateScalar opeb03013f
  all_goals try rfl

def op54ffff83 (s : State) : State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+(-16)} else {s with pc := s.pc+4}

theorem op54ffff83_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CC (-16)) s = op54ffff83 s := by
  evaluateScalar op54ffff83
  all_goals try rfl

def op8b030294 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 20 + reg s 3), pc := s.pc+4}

theorem op8b030294_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 20) (.gpr 20) (.gpr 3) .LSL 0) s = op8b030294 s := by
  evaluateScalar op8b030294
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op91008108 (s : State) : State :=
  {s with regs := s.regs.write 8 (reg s 8 + 32), pc := s.pc+4}

theorem op91008108_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 8) (.gpr 8) 32 false) s = op91008108 s := by
  evaluateScalar op91008108
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opd2800203 (s : State) : State :=
  {s with regs := s.regs.write 3 (16), pc := s.pc+4}

theorem opd2800203_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 3) 16 0) s = opd2800203 s := by
  evaluateScalar opd2800203
  all_goals try rfl

def opa90d8a66 (s : State) : State :=
  {s with mem := (s.mem.write64 (reg s 19+216) (reg s 6)).write64 (reg s 19+216+8) (reg s 2), pc := s.pc+4}

theorem opa90d8a66_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 19+216) 8 = true)
    (h1 : s.mem.canWrite (reg s 19+216+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 6) (.gpr 2) (.Offset (.gpr 19) 216)) s = opa90d8a66 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opa90d8a66
  all_goals try rfl

def opd2800007 (s : State) : State :=
  {s with regs := s.regs.write 7 (0), pc := s.pc+4}

theorem opd2800007_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 7) 0 0) s = opd2800007 s := by
  evaluateScalar opd2800007
  all_goals try rfl

def op14000004 (s : State) : State :=
  {s with pc := s.pc+16}

theorem op14000004_eq (pr : Program) (s : State) :
    pr.evalInst (.b 16) s = op14000004 s := by
  evaluateScalar op14000004
  all_goals try rfl

def opd2800147 (s : State) : State :=
  {s with regs := s.regs.write 7 (10), pc := s.pc+4}

theorem opd2800147_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 7) 10 0) s = opd2800147 s := by
  evaluateScalar opd2800147
  all_goals try rfl

def op14000002 (s : State) : State :=
  {s with pc := s.pc+8}

theorem op14000002_eq (pr : Program) (s : State) :
    pr.evalInst (.b 8) s = op14000002 s := by
  evaluateScalar op14000002
  all_goals try rfl

def opd2800127 (s : State) : State :=
  {s with regs := s.regs.write 7 (9), pc := s.pc+4}

theorem opd2800127_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 7) 9 0) s = opd2800127 s := by
  evaluateScalar opd2800127
  all_goals try rfl

def opa90006a7 (s : State) : State :=
  {s with mem := (s.mem.write64 (reg s 21) (reg s 7)).write64 (reg s 21+8) (reg s 1), pc := s.pc+4}

theorem opa90006a7_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 21) 8 = true)
    (h1 : s.mem.canWrite (reg s 21+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 7) (.gpr 1) (.Offset (.gpr 21) 0)) s = opa90006a7 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opa90006a7
  all_goals try rfl

def opd2800000 (s : State) : State :=
  {s with regs := s.regs.write 0 (0), pc := s.pc+4}

theorem opd2800000_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) s = opd2800000 s := by
  evaluateScalar opd2800000
  all_goals try rfl

def opd2800040 (s : State) : State :=
  {s with regs := s.regs.write 0 (2), pc := s.pc+4}

theorem opd2800040_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 2 0) s = opd2800040 s := by
  evaluateScalar opd2800040
  all_goals try rfl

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

def opa8c77bfd (s : State) : State :=
  {s with sp := s.sp+112, regs := (s.regs.write 29 (s.mem.read64 (s.sp))).write 30 (s.mem.read64 (s.sp+8)), pc := s.pc+4}

theorem opa8c77bfd_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp) 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 112)) s = opa8c77bfd s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa8c77bfd
  all_goals try rfl

def opd65f03c0 (s : State) : State :=
  {s with pc := reg s 30}

theorem opd65f03c0_eq (pr : Program) (s : State) :
    pr.evalInst (.ret (.gpr 30)) s = opd65f03c0 s := by
  evaluateScalar opd65f03c0
  all_goals try rfl

end Quic.FrameNewCid.ARM64
