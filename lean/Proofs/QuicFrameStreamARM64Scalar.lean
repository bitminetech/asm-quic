import Proofs.QuicFrameStreamARM64Decode

namespace Quic.FrameStream.ARM64
open Quic.Baseline
open Arm64

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execLogicalImm,execBitfield,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,MemWidth.bytes,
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

def opa9415821 (s : State) : State :=
  {s with regs := (s.regs.write 1 (s.mem.read64 (reg s 1+16))).write 22 (s.mem.read64 (reg s 1+16+8)), pc := s.pc+4}

theorem opa9415821_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 1+16) 8 = true)
    (h1 : s.mem.canRead (reg s 1+16+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 1) (.gpr 22) (.Offset (.gpr 1) 16)) s = opa9415821 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opa9415821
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

def opd280010a (s : State) : State :=
  {s with regs := s.regs.write 10 (8), pc := s.pc+4}

theorem opd280010a_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 10) 8 0) s = opd280010a s := by
  evaluateScalar opd280010a
  all_goals try rfl

def opd2800006 (s : State) : State :=
  {s with regs := s.regs.write 6 (0), pc := s.pc+4}

theorem opd2800006_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 6) 0 0) s = opd2800006 s := by
  evaluateScalar opd2800006
  all_goals try rfl

def opea0a02df (s : State) : State :=
  {s with pstate := {n := (reg s 22 &&& reg s 10).msb, z := ((reg s 22 &&& reg s 10) == 0), c := false, v := false}, pc := s.pc+4}

theorem opea0a02df_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ANDS .xzr (.gpr 22) (.gpr 10) .LSL 0) s = opea0a02df s := by
  evaluateScalar opea0a02df
  all_goals try rfl

def op54000260 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+76} else {s with pc := s.pc+4}

theorem op54000260_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 76) s = op54000260 s := by
  evaluateScalar op54000260
  all_goals try rfl

def opeb01013f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~(reg s 1)) true).2, pc := s.pc+4}

theorem opeb01013f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 1) .LSL 0) s = opeb01013f s := by
  evaluateScalar opeb01013f
  all_goals try rfl

def op54000522 (s : State) : State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+164} else {s with pc := s.pc+4}

theorem op54000522_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CS 164) s = op54000522 s := by
  evaluateScalar op54000522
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

def op54000443 (s : State) : State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+136} else {s with pc := s.pc+4}

theorem op54000443_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CC 136) s = op54000443 s := by
  evaluateScalar op54000443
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

def opf100055f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~1#64) true).2, pc := s.pc+4}

theorem opf100055f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 10) 1 false) s = opf100055f s := by
  evaluateScalar opf100055f
  all_goals try rfl

def op54fffce1 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-100)} else {s with pc := s.pc+4}

theorem op54fffce1_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE (-100)) s = op54fffce1 s := by
  evaluateScalar op54fffce1
  all_goals try rfl

def opcb090028 (s : State) : State :=
  {s with regs := s.regs.write 8 (reg s 1 - reg s 9), pc := s.pc+4}

theorem opcb090028_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 8) (.gpr 1) (.gpr 9) .LSL 0) s = opcb090028 s := by
  evaluateScalar opcb090028
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opf9402feb (s : State) : State :=
  {s with regs := s.regs.write 11 (s.mem.read64 (s.sp+88)), pc := s.pc+4}

theorem opf9402feb_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+88) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 11) (.Offset .sp 88)) s = opf9402feb s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf9402feb
  all_goals try rfl

def opeb08017f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 11) (~~~(reg s 8)) true).2, pc := s.pc+4}

theorem opeb08017f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 8) .LSL 0) s = opeb08017f s := by
  evaluateScalar opeb08017f
  all_goals try rfl

def op54000208 (s : State) : State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+64} else {s with pc := s.pc+4}

theorem op54000208_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .HI 64) s = op54000208 s := by
  evaluateScalar op54000208
  all_goals try rfl

def opf27f02df (s : State) : State :=
  {s with pstate := {n := (reg s 22 &&& 2#64).msb, z := ((reg s 22 &&& 2#64) == 0), c := false, v := false}, pc := s.pc+4}

theorem opf27f02df_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 22) 2) s = opf27f02df s := by
  evaluateScalar opf27f02df
  all_goals try rfl

def op9a8b010b (s : State) : State :=
  {s with regs := s.regs.write 11 (if ConditionHolds .EQ s.pstate then reg s 8 else reg s 11), pc := s.pc+4}

theorem op9a8b010b_eq (pr : Program) (s : State) :
    pr.evalInst (.condSelect .W64 .CSEL (.gpr 11) (.gpr 8) (.gpr 11) .EQ) s = op9a8b010b s := by
  evaluateScalar op9a8b010b
  all_goals try rfl

def opf9002feb (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+88) (reg s 11), pc := s.pc+4}

theorem opf9002feb_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+88) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 11) (.Offset .sp 88)) s = opf9002feb s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf9002feb
  all_goals try rfl

def op8b0b0137 (s : State) : State :=
  {s with regs := s.regs.write 23 (reg s 9 + reg s 11), pc := s.pc+4}

theorem op8b0b0137_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 23) (.gpr 9) (.gpr 11) .LSL 0) s = op8b0b0137 s := by
  evaluateScalar op8b0b0137
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op92400928 (s : State) : State :=
  {s with regs := s.regs.write 8 (reg s 9 &&& 7#64), pc := s.pc+4}

theorem op92400928_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .AND (.gpr 8) (.gpr 9) 7) s = op92400928 s := by
  evaluateScalar op92400928
  all_goals try rfl

def op924002ca (s : State) : State :=
  {s with regs := s.regs.write 10 (reg s 22 &&& 1#64), pc := s.pc+4}

theorem op924002ca_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .AND (.gpr 10) (.gpr 22) 1) s = op924002ca s := by
  evaluateScalar op924002ca
  all_goals try rfl

def opa9062be8 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+96) (reg s 8)).write64 (s.sp+96+8) (reg s 10), pc := s.pc+4}

theorem opa9062be8_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+96) 8 = true)
    (h2 : s.mem.canWrite (s.sp+96+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 8) (.gpr 10) (.Offset .sp 96)) s = opa9062be8 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa9062be8
  all_goals try rfl

def op927df129 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 9 &&& 18446744073709551608#64), pc := s.pc+4}

theorem op927df129_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .AND (.gpr 9) (.gpr 9) (-8)) s = op927df129 s := by
  evaluateScalar op927df129
  all_goals try rfl

def opaa1303e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 19), pc := s.pc+4}

theorem opaa1303e0_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0) s = opaa1303e0 s := by
  evaluateScalar opaa1303e0
  all_goals try rfl

def op910103e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp + 64), pc := s.pc+4}

theorem op910103e1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 64 false) s = op910103e1 s := by
  evaluateScalar op910103e1
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op8b090282 (s : State) : State :=
  {s with regs := s.regs.write 2 (reg s 20 + reg s 9), pc := s.pc+4}

theorem op8b090282_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 2) (.gpr 20) (.gpr 9) .LSL 0) s = op8b090282 s := by
  evaluateScalar op8b090282
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opaa1503e3 (s : State) : State :=
  {s with regs := s.regs.write 3 (reg s 21), pc := s.pc+4}

theorem opaa1503e3_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 3) .xzr (.gpr 21) .LSL 0) s = opaa1503e3 s := by
  evaluateScalar opaa1503e3
  all_goals try rfl

def op97fff54c (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-10960)}

theorem op97fff54c_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-10960)) s = op97fff54c s := by
  evaluateScalar op97fff54c
  all_goals try rfl

def opf90006b7 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 21+8) (reg s 23), pc := s.pc+4}

theorem opf90006b7_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 21+8) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 23) (.Offset (.gpr 21) 8)) s = opf90006b7 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf90006b7
  all_goals try rfl

def op14000002 (s : State) : State :=
  {s with pc := s.pc+8}

theorem op14000002_eq (pr : Program) (s : State) :
    pr.evalInst (.b 8) s = op14000002 s := by
  evaluateScalar op14000002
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


end Quic.FrameStream.ARM64
