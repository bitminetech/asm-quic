import Proofs.QuicCertExtsARM64Decode

namespace Quic.CertExts.ARM64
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

def opd113c3ff (s : State) : State :=
  {s with sp := s.sp-1264,pc := s.pc+4}

theorem opd113c3ff_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB .sp .sp 1264 false) s = opd113c3ff s := by
  evaluateScalar opd113c3ff
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opaa0003f3 (s : State) : State :=
  {s with regs := s.regs.write 19 (reg s 0), pc := s.pc+4}

theorem opaa0003f3_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) s = opaa0003f3 s := by
  evaluateScalar opaa0003f3
  all_goals try rfl

def opaa0203f7 (s : State) : State :=
  {s with regs := s.regs.write 23 (reg s 2), pc := s.pc+4}

theorem opaa0203f7_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 23) .xzr (.gpr 2) .LSL 0) s = opaa0203f7 s := by
  evaluateScalar opaa0203f7
  all_goals try rfl

def opa9405035 (s : State) : State :=
  {s with regs := (s.regs.write 21 (s.mem.read64 (reg s 1))).write 20 (s.mem.read64 (reg s 1+8)), pc := s.pc+4}

theorem opa9405035_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 1) 8 = true)
    (h1 : s.mem.canRead (reg s 1+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 21) (.gpr 20) (.Offset (.gpr 1) 0)) s = opa9405035 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opa9405035
  all_goals try rfl

def opf90017f4 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+40) (reg s 20), pc := s.pc+4}

theorem opf90017f4_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+40) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 20) (.Offset .sp 40)) s = opf90017f4 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf90017f4
  all_goals try rfl

def opa9037fff (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+48) (0)).write64 (s.sp+48+8) (0), pc := s.pc+4}

theorem opa9037fff_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+48) 8 = true)
    (h2 : s.mem.canWrite (s.sp+48+8) 8 = true) :
    pr.evalInst (.stp .W64 .xzr .xzr (.Offset .sp 48)) s = opa9037fff s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa9037fff
  all_goals try rfl

def op8b150295 (s : State) : State :=
  {s with regs := s.regs.write 21 (reg s 20 + reg s 21), pc := s.pc+4}

theorem op8b150295_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 21) (.gpr 20) (.gpr 21) .LSL 0) s = op8b150295 s := by
  evaluateScalar op8b150295
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op910183f8 (s : State) : State :=
  {s with regs := s.regs.write 24 (s.sp + 96), pc := s.pc+4}

theorem op910183f8_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 24) .sp 96 false) s = op910183f8 s := by
  evaluateScalar op910183f8
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opcb1402a9 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 21 - reg s 20), pc := s.pc+4}

theorem opcb1402a9_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 9) (.gpr 21) (.gpr 20) .LSL 0) s = opcb1402a9 s := by
  evaluateScalar opcb1402a9
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opa90053e9 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp) (reg s 9)).write64 (s.sp+8) (reg s 20), pc := s.pc+4}

theorem opa90053e9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp) 8 = true)
    (h2 : s.mem.canWrite (s.sp+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 9) (.gpr 20) (.Offset .sp 0)) s = opa90053e9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa90053e9
  all_goals try rfl

def opaa1303e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 19), pc := s.pc+4}

theorem opaa1303e0_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0) s = opaa1303e0 s := by
  evaluateScalar opaa1303e0
  all_goals try rfl

def op910003e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp), pc := s.pc+4}

theorem op910003e1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 0 false) s = op910003e1 s := by
  evaluateScalar op910003e1
  all_goals try rfl

def op910043e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp + 16), pc := s.pc+4}

theorem op910043e2_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 16 false) s = op910043e2 s := by
  evaluateScalar op910043e2
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op97fffcec (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-3152)}

theorem op97fffcec_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-3152)) s = op97fffcec s := by
  evaluateScalar op97fffcec
  all_goals try rfl

def opb5001420 (s : State) : State :=
  if ((reg s 0 == 0#64) != true) then {s with pc := s.pc+644} else {s with pc := s.pc+4}

theorem opb5001420_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 true (.gpr 0) 644) s = opb5001420 s := by
  evaluateScalar opb5001420
  all_goals try rfl

def opa94113e3 (s : State) : State :=
  {s with regs := (s.regs.write 3 (s.mem.read64 (s.sp+16))).write 4 (s.mem.read64 (s.sp+16+8)), pc := s.pc+4}

theorem opa94113e3_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true)
    (h2 : s.mem.canRead (s.sp+16+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 3) (.gpr 4) (.Offset .sp 16)) s = opa94113e3 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa94113e3
  all_goals try rfl

def opf94013e5 (s : State) : State :=
  {s with regs := s.regs.write 5 (s.mem.read64 (s.sp+32)), pc := s.pc+4}

theorem opf94013e5_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 5) (.Offset .sp 32)) s = opf94013e5 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf94013e5
  all_goals try rfl

def op8b040284 (s : State) : State :=
  {s with regs := s.regs.write 4 (reg s 20 + reg s 4), pc := s.pc+4}

theorem op8b040284_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 4) (.gpr 20) (.gpr 4) .LSL 0) s = op8b040284 s := by
  evaluateScalar op8b040284
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op8b050285 (s : State) : State :=
  {s with regs := s.regs.write 5 (reg s 20 + reg s 5), pc := s.pc+4}

theorem op8b050285_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 5) (.gpr 20) (.gpr 5) .LSL 0) s = op8b050285 s := by
  evaluateScalar op8b050285
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opf100c07f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 3) (~~~48#64) true).2, pc := s.pc+4}

theorem opf100c07f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 3) 48 false) s = opf100c07f s := by
  evaluateScalar opf100c07f
  all_goals try rfl

def op54001361 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+620} else {s with pc := s.pc+4}

theorem op54001361_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 620) s = op54001361 s := by
  evaluateScalar op54001361
  all_goals try rfl

def opeb1500bf (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 5) (~~~(reg s 21)) true).2, pc := s.pc+4}

theorem opeb1500bf_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 21) .LSL 0) s = opeb1500bf s := by
  evaluateScalar opeb1500bf
  all_goals try rfl

def op54001321 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+612} else {s with pc := s.pc+4}

theorem op54001321_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 612) s = op54001321 s := by
  evaluateScalar op54001321
  all_goals try rfl

def opaa0403f4 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 4), pc := s.pc+4}

theorem opaa0403f4_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 4) .LSL 0) s = opaa0403f4 s := by
  evaluateScalar opaa0403f4
  all_goals try rfl

def opeb15029f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 20) (~~~(reg s 21)) true).2, pc := s.pc+4}

theorem opeb15029f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 20) (.gpr 21) .LSL 0) s = opeb15029f s := by
  evaluateScalar opeb15029f
  all_goals try rfl

def op54001240 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+584} else {s with pc := s.pc+4}

theorem op54001240_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 584) s = op54001240 s := by
  evaluateScalar op54001240
  all_goals try rfl

def op97fffcda (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-3224)}

theorem op97fffcda_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-3224)) s = op97fffcda s := by
  evaluateScalar op97fffcda
  all_goals try rfl

def opb50011e0 (s : State) : State :=
  if ((reg s 0 == 0#64) != true) then {s with pc := s.pc+572} else {s with pc := s.pc+4}

theorem opb50011e0_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 true (.gpr 0) 572) s = opb50011e0 s := by
  evaluateScalar opb50011e0
  all_goals try rfl

def op54001121 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+548} else {s with pc := s.pc+4}

theorem op54001121_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 548) s = op54001121 s := by
  evaluateScalar op54001121
  all_goals try rfl

def opaa0503f6 (s : State) : State :=
  {s with regs := s.regs.write 22 (reg s 5), pc := s.pc+4}

theorem opaa0503f6_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 5) .LSL 0) s = opaa0503f6 s := by
  evaluateScalar opaa0503f6
  all_goals try rfl

def opcb1402c9 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 22 - reg s 20), pc := s.pc+4}

theorem opcb1402c9_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 9) (.gpr 22) (.gpr 20) .LSL 0) s = opcb1402c9 s := by
  evaluateScalar opcb1402c9
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op97fffccb (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-3284)}

theorem op97fffccb_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-3284)) s = op97fffccb s := by
  evaluateScalar op97fffccb
  all_goals try rfl

def opb5001000 (s : State) : State :=
  if ((reg s 0 == 0#64) != true) then {s with pc := s.pc+512} else {s with pc := s.pc+4}

theorem opb5001000_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 true (.gpr 0) 512) s = opb5001000 s := by
  evaluateScalar opb5001000
  all_goals try rfl

def opf100187f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 3) (~~~6#64) true).2, pc := s.pc+4}

theorem opf100187f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 3) 6 false) s = opf100187f s := by
  evaluateScalar opf100187f
  all_goals try rfl

def op54000f41 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+488} else {s with pc := s.pc+4}

theorem op54000f41_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 488) s = op54000f41 s := by
  evaluateScalar op54000f41
  all_goals try rfl

def opaa0403f9 (s : State) : State :=
  {s with regs := s.regs.write 25 (reg s 4), pc := s.pc+4}

theorem opaa0403f9_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 25) .xzr (.gpr 4) .LSL 0) s = opaa0403f9 s := by
  evaluateScalar opaa0403f9
  all_goals try rfl

def opcb0400ba (s : State) : State :=
  {s with regs := s.regs.write 26 (reg s 5 - reg s 4), pc := s.pc+4}

theorem opcb0400ba_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 26) (.gpr 5) (.gpr 4) .LSL 0) s = opcb0400ba s := by
  evaluateScalar opcb0400ba
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opb4000efa (s : State) : State :=
  if (reg s 26 == 0#64) then {s with pc := s.pc+476} else {s with pc := s.pc+4}

theorem opb4000efa_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 26) 476) s = opb4000efa s := by
  evaluateScalar opb4000efa
  all_goals try rfl

def opaa0503f4 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 5), pc := s.pc+4}

theorem opaa0503f4_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 5) .LSL 0) s = opaa0503f4 s := by
  evaluateScalar opaa0503f4
  all_goals try rfl

def opaa1903e9 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 25), pc := s.pc+4}

theorem opaa1903e9_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 9) .xzr (.gpr 25) .LSL 0) s = opaa1903e9 s := by
  evaluateScalar opaa1903e9
  all_goals try rfl

def opd280000a (s : State) : State :=
  {s with regs := s.regs.write 10 (0), pc := s.pc+4}

theorem opd280000a_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 10) 0 0) s = opd280000a s := by
  evaluateScalar opd280000a
  all_goals try rfl

def opd280001c (s : State) : State :=
  {s with regs := s.regs.write 28 (0), pc := s.pc+4}

theorem opd280001c_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 28) 0 0) s = opd280001c s := by
  evaluateScalar opd280001c
  all_goals try rfl

def op38696a6b (s : State) : State :=
  {s with regs := s.regs.write 11 ((s.mem.read8 (reg s 19+reg s 9)).setWidth 64), pc := s.pc+4}

theorem op38696a6b_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+reg s 9) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 11) (.RegOffset (.gpr 19) (.gpr 9) .UXTX 0)) s = op38696a6b s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op38696a6b
  all_goals try rfl
  all_goals simp [extendVal, *]
  all_goals intro bad; exact False.elim (Bool.noConfusion (h0.symm.trans bad))

def op3738006a (s : State) : State :=
  if ((reg s 10).setWidth 32).getLsbD 7 then {s with pc := s.pc+12} else {s with pc := s.pc+4}

theorem op3738006a_eq (pr : Program) (s : State) :
    pr.evalInst (.tbz .W32 true (.gpr 10) 7 12) s = op3738006a s := by
  evaluateScalar op3738006a
  all_goals try rfl

def opf102017f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 11) (~~~128#64) true).2, pc := s.pc+4}

theorem opf102017f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 11) 128 false) s = opf102017f s := by
  evaluateScalar opf102017f
  all_goals try rfl

def op54000de0 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+444} else {s with pc := s.pc+4}

theorem op54000de0_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 444) s = op54000de0 s := by
  evaluateScalar op54000de0
  all_goals try rfl

def opd378df9c (s : State) : State :=
  {s with regs := s.regs.write 28 (reg s 28 <<< 8), pc := s.pc+4}

theorem opd378df9c_eq (pr : Program) (s : State) :
    pr.evalInst (.bitfield .W64 .UBFM (.gpr 28) (.gpr 28) 56 55) s = opd378df9c s := by
  evaluateScalar opd378df9c
  all_goals try rfl

def opaa0b039c (s : State) : State :=
  {s with regs := s.regs.write 28 (reg s 28 ||| reg s 11), pc := s.pc+4}

theorem opaa0b039c_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 28) (.gpr 28) (.gpr 11) .LSL 0) s = opaa0b039c s := by
  evaluateScalar opaa0b039c
  all_goals try rfl

def opaa0b03ea (s : State) : State :=
  {s with regs := s.regs.write 10 (reg s 11), pc := s.pc+4}

theorem opaa0b03ea_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 10) .xzr (.gpr 11) .LSL 0) s = opaa0b03ea s := by
  evaluateScalar opaa0b03ea
  all_goals try rfl

def op91000529 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 9 + 1), pc := s.pc+4}

theorem op91000529_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false) s = op91000529 s := by
  evaluateScalar op91000529
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opeb14013f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~(reg s 20)) true).2, pc := s.pc+4}

theorem opeb14013f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 20) .LSL 0) s = opeb14013f s := by
  evaluateScalar opeb14013f
  all_goals try rfl

def op54fffee3 (s : State) : State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+(-36)} else {s with pc := s.pc+4}

theorem op54fffee3_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CC (-36)) s = op54fffee3 s := by
  evaluateScalar op54fffee3
  all_goals try rfl

def op37380d0a (s : State) : State :=
  if ((reg s 10).setWidth 32).getLsbD 7 then {s with pc := s.pc+416} else {s with pc := s.pc+4}

theorem op37380d0a_eq (pr : Program) (s : State) :
    pr.evalInst (.tbz .W32 true (.gpr 10) 7 416) s = op37380d0a s := by
  evaluateScalar op37380d0a
  all_goals try rfl

def op910183e9 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.sp + 96), pc := s.pc+4}

theorem op910183e9_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 9) .sp 96 false) s = op910183e9 s := by
  evaluateScalar op910183e9
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opeb18013f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~(reg s 24)) true).2, pc := s.pc+4}

theorem opeb18013f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 24) .LSL 0) s = opeb18013f s := by
  evaluateScalar opeb18013f
  all_goals try rfl

def op54000220 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+68} else {s with pc := s.pc+4}

theorem op54000220_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 68) s = op54000220 s := by
  evaluateScalar op54000220
  all_goals try rfl

def op7940012a (s : State) : State :=
  {s with regs := s.regs.write 10 ((s.mem.read16 (reg s 9)).setWidth 64), pc := s.pc+4}

theorem op7940012a_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 9) 2 = true) :
    pr.evalInst (.ldr .W32 .H16 false (.gpr 10) (.Offset (.gpr 9) 0)) s = op7940012a s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op7940012a
  all_goals try rfl

def op7940052b (s : State) : State :=
  {s with regs := s.regs.write 11 ((s.mem.read16 (reg s 9+2)).setWidth 64), pc := s.pc+4}

theorem op7940052b_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 9+2) 2 = true) :
    pr.evalInst (.ldr .W32 .H16 false (.gpr 11) (.Offset (.gpr 9) 2)) s = op7940052b s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op7940052b
  all_goals try rfl

def op91001129 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 9 + 4), pc := s.pc+4}

theorem op91001129_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 4 false) s = op91001129 s := by
  evaluateScalar op91001129
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opeb1a017f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 11) (~~~(reg s 26)) true).2, pc := s.pc+4}

theorem opeb1a017f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 26) .LSL 0) s = opeb1a017f s := by
  evaluateScalar opeb1a017f
  all_goals try rfl

def op54ffff41 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-24)} else {s with pc := s.pc+4}

theorem op54ffff41_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE (-24)) s = op54ffff41 s := by
  evaluateScalar op54ffff41
  all_goals try rfl

def op8b0a026a (s : State) : State :=
  {s with regs := s.regs.write 10 (reg s 19 + reg s 10), pc := s.pc+4}

theorem op8b0a026a_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 10) (.gpr 19) (.gpr 10) .LSL 0) s = op8b0a026a s := by
  evaluateScalar op8b0a026a
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op8b19026b (s : State) : State :=
  {s with regs := s.regs.write 11 (reg s 19 + reg s 25), pc := s.pc+4}

theorem op8b19026b_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 11) (.gpr 19) (.gpr 25) .LSL 0) s = op8b19026b s := by
  evaluateScalar op8b19026b
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opd280000c (s : State) : State :=
  {s with regs := s.regs.write 12 (0), pc := s.pc+4}

theorem opd280000c_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 12) 0 0) s = opd280000c s := by
  evaluateScalar opd280000c
  all_goals try rfl

def op386c694d (s : State) : State :=
  {s with regs := s.regs.write 13 ((s.mem.read8 (reg s 10+reg s 12)).setWidth 64), pc := s.pc+4}

theorem op386c694d_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 10+reg s 12) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 13) (.RegOffset (.gpr 10) (.gpr 12) .UXTX 0)) s = op386c694d s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op386c694d
  all_goals try rfl
  all_goals simp [extendVal, *]
  all_goals intro bad; exact False.elim (Bool.noConfusion (h0.symm.trans bad))

def op386c696e (s : State) : State :=
  {s with regs := s.regs.write 14 ((s.mem.read8 (reg s 11+reg s 12)).setWidth 64), pc := s.pc+4}

theorem op386c696e_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 11+reg s 12) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 14) (.RegOffset (.gpr 11) (.gpr 12) .UXTX 0)) s = op386c696e s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op386c696e
  all_goals try rfl
  all_goals simp [extendVal, *]
  all_goals intro bad; exact False.elim (Bool.noConfusion (h0.symm.trans bad))

def opeb0e01bf (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 13) (~~~(reg s 14)) true).2, pc := s.pc+4}

theorem opeb0e01bf_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 13) (.gpr 14) .LSL 0) s = opeb0e01bf s := by
  evaluateScalar opeb0e01bf
  all_goals try rfl

def op54fffe61 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-52)} else {s with pc := s.pc+4}

theorem op54fffe61_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE (-52)) s = op54fffe61 s := by
  evaluateScalar op54fffe61
  all_goals try rfl

def op9100058c (s : State) : State :=
  {s with regs := s.regs.write 12 (reg s 12 + 1), pc := s.pc+4}

theorem op9100058c_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 12) (.gpr 12) 1 false) s = op9100058c s := by
  evaluateScalar op9100058c
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opeb1a019f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 12) (~~~(reg s 26)) true).2, pc := s.pc+4}

theorem opeb1a019f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 26) .LSL 0) s = opeb1a019f s := by
  evaluateScalar opeb1a019f
  all_goals try rfl

def op54ffff43 (s : State) : State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+(-24)} else {s with pc := s.pc+4}

theorem op54ffff43_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CC (-24)) s = op54ffff43 s := by
  evaluateScalar op54ffff43
  all_goals try rfl

def op14000055 (s : State) : State :=
  {s with pc := s.pc+340}

theorem op14000055_eq (pr : Program) (s : State) :
    pr.evalInst (.b 340) s = op14000055 s := by
  evaluateScalar op14000055
  all_goals try rfl

def opd280001b (s : State) : State :=
  {s with regs := s.regs.write 27 (0), pc := s.pc+4}

theorem opd280001b_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 27) 0 0) s = opd280001b s := by
  evaluateScalar opd280001b
  all_goals try rfl

def op97fffc98 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-3488)}

theorem op97fffc98_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-3488)) s = op97fffc98 s := by
  evaluateScalar op97fffc98
  all_goals try rfl

def opb50009a0 (s : State) : State :=
  if ((reg s 0 == 0#64) != true) then {s with pc := s.pc+308} else {s with pc := s.pc+4}

theorem opb50009a0_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 true (.gpr 0) 308) s = opb50009a0 s := by
  evaluateScalar opb50009a0
  all_goals try rfl

def opf100047f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 3) (~~~1#64) true).2, pc := s.pc+4}

theorem opf100047f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 3) 1 false) s = opf100047f s := by
  evaluateScalar opf100047f
  all_goals try rfl

def op54000281 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+80} else {s with pc := s.pc+4}

theorem op54000281_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 80) s = op54000281 s := by
  evaluateScalar op54000281
  all_goals try rfl

def opcb0400a9 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 5 - reg s 4), pc := s.pc+4}

theorem opcb0400a9_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 9) (.gpr 5) (.gpr 4) .LSL 0) s = opcb0400a9 s := by
  evaluateScalar opcb0400a9
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opf100053f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~1#64) true).2, pc := s.pc+4}

theorem opf100053f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 9) 1 false) s = opf100053f s := by
  evaluateScalar opf100053f
  all_goals try rfl

def op54000881 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+272} else {s with pc := s.pc+4}

theorem op54000881_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 272) s = op54000881 s := by
  evaluateScalar op54000881
  all_goals try rfl

def op38646a69 (s : State) : State :=
  {s with regs := s.regs.write 9 ((s.mem.read8 (reg s 19+reg s 4)).setWidth 64), pc := s.pc+4}

theorem op38646a69_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+reg s 4) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 9) (.RegOffset (.gpr 19) (.gpr 4) .UXTX 0)) s = op38646a69 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op38646a69
  all_goals try rfl
  all_goals simp [extendVal, *]
  all_goals intro bad; exact False.elim (Bool.noConfusion (h0.symm.trans bad))

def opf103fd3f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~255#64) true).2, pc := s.pc+4}

theorem opf103fd3f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 9) 255 false) s = opf103fd3f s := by
  evaluateScalar opf103fd3f
  all_goals try rfl

def op54000821 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+260} else {s with pc := s.pc+4}

theorem op54000821_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 260) s = op54000821 s := by
  evaluateScalar op54000821
  all_goals try rfl

def opd280003b (s : State) : State :=
  {s with regs := s.regs.write 27 (1), pc := s.pc+4}

theorem opd280003b_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 27) 1 0) s = opd280003b s := by
  evaluateScalar opd280003b
  all_goals try rfl

def op97fffc83 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-3572)}

theorem op97fffc83_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-3572)) s = op97fffc83 s := by
  evaluateScalar op97fffc83
  all_goals try rfl

def opb5000700 (s : State) : State :=
  if ((reg s 0 == 0#64) != true) then {s with pc := s.pc+224} else {s with pc := s.pc+4}

theorem opb5000700_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 true (.gpr 0) 224) s = opb5000700 s := by
  evaluateScalar opb5000700
  all_goals try rfl

def opf100107f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 3) (~~~4#64) true).2, pc := s.pc+4}

theorem opf100107f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 3) 4 false) s = opf100107f s := by
  evaluateScalar opf100107f
  all_goals try rfl

def op54000641 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+200} else {s with pc := s.pc+4}

theorem op54000641_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 200) s = op54000641 s := by
  evaluateScalar op54000641
  all_goals try rfl

def opeb1600bf (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 5) (~~~(reg s 22)) true).2, pc := s.pc+4}

theorem opeb1600bf_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 22) .LSL 0) s = opeb1600bf s := by
  evaluateScalar opeb1600bf
  all_goals try rfl

def op54000601 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+192} else {s with pc := s.pc+4}

theorem op54000601_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 192) s = op54000601 s := by
  evaluateScalar op54000601
  all_goals try rfl

def op79000319 (s : State) : State :=
  {s with mem := s.mem.write16 (reg s 24) ((reg s 25).setWidth 16), pc := s.pc+4}

theorem op79000319_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 24) 2 = true) :
    pr.evalInst (.str .H16 (.gpr 25) (.Offset (.gpr 24) 0)) s = op79000319 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op79000319
  all_goals try rfl

def op7900071a (s : State) : State :=
  {s with mem := s.mem.write16 (reg s 24+2) ((reg s 26).setWidth 16), pc := s.pc+4}

theorem op7900071a_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 24+2) 2 = true) :
    pr.evalInst (.str .H16 (.gpr 26) (.Offset (.gpr 24) 2)) s = op7900071a s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op7900071a
  all_goals try rfl

def op91001318 (s : State) : State :=
  {s with regs := s.regs.write 24 (reg s 24 + 4), pc := s.pc+4}

theorem op91001318_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 24) (.gpr 24) 4 false) s = op91001318 s := by
  evaluateScalar op91001318
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opf1002b5f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 26) (~~~10#64) true).2, pc := s.pc+4}

theorem opf1002b5f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 26) 10 false) s = opf1002b5f s := by
  evaluateScalar opf1002b5f
  all_goals try rfl

def op54000261 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+76} else {s with pc := s.pc+4}

theorem op54000261_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 76) s = op54000261 s := by
  evaluateScalar op54000261
  all_goals try rfl

def opd2802029 (s : State) : State :=
  {s with regs := s.regs.write 9 (257), pc := s.pc+4}

theorem opd2802029_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 257 0) s = opd2802029 s := by
  evaluateScalar opd2802029
  all_goals try rfl

def opf2b44b49 (s : State) : State :=
  {s with regs := s.regs.write 9 ((reg s 9 &&& ~~~(65535#64 <<< 16)) ||| (41562#64 <<< 16)), pc := s.pc+4}

theorem opf2b44b49_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 9) 41562 16) s = opf2b44b49 s := by
  evaluateScalar opf2b44b49
  all_goals try rfl

def opf2c03069 (s : State) : State :=
  {s with regs := s.regs.write 9 ((reg s 9 &&& ~~~(65535#64 <<< 32)) ||| (387#64 <<< 32)), pc := s.pc+4}

theorem opf2c03069_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 9) 387 32) s = opf2c03069 s := by
  evaluateScalar opf2c03069
  all_goals try rfl

def opf2e02089 (s : State) : State :=
  {s with regs := s.regs.write 9 ((reg s 9 &&& ~~~(65535#64 <<< 48)) ||| (260#64 <<< 48)), pc := s.pc+4}

theorem opf2e02089_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVK (.gpr 9) 260 48) s = opf2e02089 s := by
  evaluateScalar opf2e02089
  all_goals try rfl

def opeb09039f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 28) (~~~(reg s 9)) true).2, pc := s.pc+4}

theorem opeb09039f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 28) (.gpr 9) .LSL 0) s = opeb09039f s := by
  evaluateScalar opeb09039f
  all_goals try rfl

def op540001a1 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+52} else {s with pc := s.pc+4}

theorem op540001a1_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 52) s = op540001a1 s := by
  evaluateScalar op540001a1
  all_goals try rfl

def op8b190269 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 19 + reg s 25), pc := s.pc+4}

theorem op8b190269_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 9) (.gpr 19) (.gpr 25) .LSL 0) s = op8b190269 s := by
  evaluateScalar op8b190269
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op3940012a (s : State) : State :=
  {s with regs := s.regs.write 10 ((s.mem.read8 (reg s 9)).setWidth 64), pc := s.pc+4}

theorem op3940012a_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 9) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 10) (.Offset (.gpr 9) 0)) s = op3940012a s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op3940012a
  all_goals try rfl

def opf100ad5f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~43#64) true).2, pc := s.pc+4}

theorem opf100ad5f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 10) 43 false) s = opf100ad5f s := by
  evaluateScalar opf100ad5f
  all_goals try rfl

def op54000121 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+36} else {s with pc := s.pc+4}

theorem op54000121_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 36) s = op54000121 s := by
  evaluateScalar op54000121
  all_goals try rfl

def op3940052a (s : State) : State :=
  {s with regs := s.regs.write 10 ((s.mem.read8 (reg s 9+1)).setWidth 64), pc := s.pc+4}

theorem op3940052a_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 9+1) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 10) (.Offset (.gpr 9) 1)) s = op3940052a s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op3940052a
  all_goals try rfl

def opf100195f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~6#64) true).2, pc := s.pc+4}

theorem opf100195f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 10) 6 false) s = opf100195f s := by
  evaluateScalar opf100195f
  all_goals try rfl

def op540000c1 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+24} else {s with pc := s.pc+4}

theorem op540000c1_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 24) s = op540000c1 s := by
  evaluateScalar op540000c1
  all_goals try rfl

def opf94017e9 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (s.sp+40)), pc := s.pc+4}

theorem opf94017e9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+40) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 40)) s = opf94017e9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf94017e9
  all_goals try rfl

def opcb090084 (s : State) : State :=
  {s with regs := s.regs.write 4 (reg s 4 - reg s 9), pc := s.pc+4}

theorem opcb090084_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 4) (.gpr 4) (.gpr 9) .LSL 0) s = opcb090084 s := by
  evaluateScalar opcb090084
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opcb0900a5 (s : State) : State :=
  {s with regs := s.regs.write 5 (reg s 5 - reg s 9), pc := s.pc+4}

theorem opcb0900a5_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 5) (.gpr 5) (.gpr 9) .LSL 0) s = opcb0900a5 s := by
  evaluateScalar opcb0900a5
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opa90317e4 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+48) (reg s 4)).write64 (s.sp+48+8) (reg s 5), pc := s.pc+4}

theorem opa90317e4_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+48) 8 = true)
    (h2 : s.mem.canWrite (s.sp+48+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 4) (.gpr 5) (.Offset .sp 48)) s = opa90317e4 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa90317e4
  all_goals try rfl

def op14000013 (s : State) : State :=
  {s with pc := s.pc+76}

theorem op14000013_eq (pr : Program) (s : State) :
    pr.evalInst (.b 76) s = op14000013 s := by
  evaluateScalar op14000013
  all_goals try rfl

def opb400025b (s : State) : State :=
  if (reg s 27 == 0#64) then {s with pc := s.pc+72} else {s with pc := s.pc+4}

theorem opb400025b_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 27) 72) s = opb400025b s := by
  evaluateScalar opb400025b
  all_goals try rfl

def opf1000f5f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 26) (~~~3#64) true).2, pc := s.pc+4}

theorem opf1000f5f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 26) 3 false) s = opf1000f5f s := by
  evaluateScalar opf1000f5f
  all_goals try rfl

def op540002c1 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+88} else {s with pc := s.pc+4}

theorem op540002c1_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 88) s = op540002c1 s := by
  evaluateScalar op540002c1
  all_goals try rfl

def op3940052b (s : State) : State :=
  {s with regs := s.regs.write 11 ((s.mem.read8 (reg s 9+1)).setWidth 64), pc := s.pc+4}

theorem op3940052b_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 9+1) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 11) (.Offset (.gpr 9) 1)) s = op3940052b s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op3940052b
  all_goals try rfl

def op3940092c (s : State) : State :=
  {s with regs := s.regs.write 12 ((s.mem.read8 (reg s 9+2)).setWidth 64), pc := s.pc+4}

theorem op3940092c_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 9+2) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 12) (.Offset (.gpr 9) 2)) s = op3940092c s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op3940092c
  all_goals try rfl

def op390103ea (s : State) : State :=
  {s with mem := s.mem.write8 (s.sp+64) ((reg s 10).setWidth 8), pc := s.pc+4}

theorem op390103ea_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+64) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 10) (.Offset .sp 64)) s = op390103ea s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op390103ea
  all_goals try rfl

def op390107eb (s : State) : State :=
  {s with mem := s.mem.write8 (s.sp+65) ((reg s 11).setWidth 8), pc := s.pc+4}

theorem op390107eb_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+65) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 11) (.Offset .sp 65)) s = op390107eb s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op390107eb
  all_goals try rfl

def op39010bec (s : State) : State :=
  {s with mem := s.mem.write8 (s.sp+66) ((reg s 12).setWidth 8), pc := s.pc+4}

theorem op39010bec_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+66) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 12) (.Offset .sp 66)) s = op39010bec s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar op39010bec
  all_goals try rfl

def opf90027fa (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+72) (reg s 26), pc := s.pc+4}

theorem opf90027fa_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+72) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 26) (.Offset .sp 72)) s = opf90027fa s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf90027fa
  all_goals try rfl

def op910103e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.sp + 64), pc := s.pc+4}

theorem op910103e0_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) .sp 64 false) s = op910103e0 s := by
  evaluateScalar op910103e0
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op910123e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp + 72), pc := s.pc+4}

theorem op910123e1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 72 false) s = op910123e1 s := by
  evaluateScalar op910123e1
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op910143e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp + 80), pc := s.pc+4}

theorem op910143e2_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 80 false) s = op910143e2 s := by
  evaluateScalar op910143e2
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op94000020 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+128}

theorem op94000020_eq (pr : Program) (s : State) :
    pr.evalInst (.bl 128) s = op94000020 s := by
  evaluateScalar op94000020
  all_goals try rfl

def opb5000120 (s : State) : State :=
  if ((reg s 0 == 0#64) != true) then {s with pc := s.pc+36} else {s with pc := s.pc+4}

theorem opb5000120_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 true (.gpr 0) 36) s = opb5000120 s := by
  evaluateScalar opb5000120
  all_goals try rfl

def opf9402be9 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (s.sp+80)), pc := s.pc+4}

theorem opf9402be9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+80) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 80)) s = opf9402be9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf9402be9
  all_goals try rfl

def opb40000e9 (s : State) : State :=
  if (reg s 9 == 0#64) then {s with pc := s.pc+28} else {s with pc := s.pc+4}

theorem opb40000e9_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 9) 28) s = opb40000e9 s := by
  evaluateScalar opb40000e9
  all_goals try rfl

def opaa1603f4 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 22), pc := s.pc+4}

theorem opaa1603f4_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 22) .LSL 0) s = opaa1603f4 s := by
  evaluateScalar opaa1603f4
  all_goals try rfl

def op17ffff6e (s : State) : State :=
  {s with pc := s.pc+(-584)}

theorem op17ffff6e_eq (pr : Program) (s : State) :
    pr.evalInst (.b (-584)) s = op17ffff6e s := by
  evaluateScalar op17ffff6e
  all_goals try rfl

def opa94317e4 (s : State) : State :=
  {s with regs := (s.regs.write 4 (s.mem.read64 (s.sp+48))).write 5 (s.mem.read64 (s.sp+48+8)), pc := s.pc+4}

theorem opa94317e4_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+48) 8 = true)
    (h2 : s.mem.canRead (s.sp+48+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 4) (.gpr 5) (.Offset .sp 48)) s = opa94317e4 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa94317e4
  all_goals try rfl

def opb4000064 (s : State) : State :=
  if (reg s 4 == 0#64) then {s with pc := s.pc+12} else {s with pc := s.pc+4}

theorem opb4000064_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 4) 12) s = opb4000064 s := by
  evaluateScalar opb4000064
  all_goals try rfl

def opd2800023 (s : State) : State :=
  {s with regs := s.regs.write 3 (1), pc := s.pc+4}

theorem opd2800023_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 3) 1 0) s = opd2800023 s := by
  evaluateScalar opd2800023
  all_goals try rfl

def op14000004 (s : State) : State :=
  {s with pc := s.pc+16}

theorem op14000004_eq (pr : Program) (s : State) :
    pr.evalInst (.b 16) s = op14000004 s := by
  evaluateScalar op14000004
  all_goals try rfl

def opd2800003 (s : State) : State :=
  {s with regs := s.regs.write 3 (0), pc := s.pc+4}

theorem opd2800003_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 3) 0 0) s = opd2800003 s := by
  evaluateScalar opd2800003
  all_goals try rfl

def opd2800004 (s : State) : State :=
  {s with regs := s.regs.write 4 (0), pc := s.pc+4}

theorem opd2800004_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 4) 0 0) s = opd2800004 s := by
  evaluateScalar opd2800004
  all_goals try rfl

def opd2800005 (s : State) : State :=
  {s with regs := s.regs.write 5 (0), pc := s.pc+4}

theorem opd2800005_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 5) 0 0) s = opd2800005 s := by
  evaluateScalar opd2800005
  all_goals try rfl

def opa90012e3 (s : State) : State :=
  {s with mem := (s.mem.write64 (reg s 23) (reg s 3)).write64 (reg s 23+8) (reg s 4), pc := s.pc+4}

theorem opa90012e3_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 23) 8 = true)
    (h1 : s.mem.canWrite (reg s 23+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 3) (.gpr 4) (.Offset (.gpr 23) 0)) s = opa90012e3 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opa90012e3
  all_goals try rfl

def opf9000ae5 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 23+16) (reg s 5), pc := s.pc+4}

theorem opf9000ae5_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 23+16) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 5) (.Offset (.gpr 23) 16)) s = opf9000ae5 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9000ae5
  all_goals try rfl

def opd2800000 (s : State) : State :=
  {s with regs := s.regs.write 0 (0), pc := s.pc+4}

theorem opd2800000_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) s = opd2800000 s := by
  evaluateScalar opd2800000
  all_goals try rfl

def op9113c3ff (s : State) : State :=
  {s with sp := s.sp+1264,pc := s.pc+4}

theorem op9113c3ff_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .sp .sp 1264 false) s = op9113c3ff s := by
  evaluateScalar op9113c3ff
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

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

def opd65f03c0 (s : State) : State :=
  {s with pc := reg s 30}

theorem opd65f03c0_eq (pr : Program) (s : State) :
    pr.evalInst (.ret (.gpr 30)) s = opd65f03c0 s := by
  evaluateScalar opd65f03c0
  all_goals try rfl

end Quic.CertExts.ARM64
