import Proofs.QuicSegmentAddARM64Decode

namespace Quic.SegmentAdd.ARM64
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

def opaa0003fb (s : State) : State :=
  {s with regs := s.regs.write 27 (reg s 0), pc := s.pc+4}

theorem opaa0003fb_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 27) .xzr (.gpr 0) .LSL 0) s = opaa0003fb s := by
  evaluateScalar opaa0003fb
  all_goals try rfl

def opaa0303f3 (s : State) : State :=
  {s with regs := s.regs.write 19 (reg s 3), pc := s.pc+4}

theorem opaa0303f3_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 3) .LSL 0) s = opaa0303f3 s := by
  evaluateScalar opaa0303f3
  all_goals try rfl

def opa9405429 (s : State) : State :=
  {s with regs := (s.regs.write 9 (s.mem.read64 (reg s 1))).write 21 (s.mem.read64 (reg s 1+8)), pc := s.pc+4}

theorem opa9405429_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 1) 8 = true)
    (h1 : s.mem.canRead (reg s 1+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 9) (.gpr 21) (.Offset (.gpr 1) 0)) s = opa9405429 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opa9405429
  all_goals try rfl

def opa9412837 (s : State) : State :=
  {s with regs := (s.regs.write 23 (s.mem.read64 (reg s 1+16))).write 10 (s.mem.read64 (reg s 1+16+8)), pc := s.pc+4}

theorem opa9412837_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 1+16) 8 = true)
    (h1 : s.mem.canRead (reg s 1+16+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 23) (.gpr 10) (.Offset (.gpr 1) 16)) s = opa9412837 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opa9412837
  all_goals try rfl

def op8b0a0056 (s : State) : State :=
  {s with regs := s.regs.write 22 (reg s 2 + reg s 10), pc := s.pc+4}

theorem op8b0a0056_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 22) (.gpr 2) (.gpr 10) .LSL 0) s = op8b0a0056 s := by
  evaluateScalar op8b0a0056
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op8b090378 (s : State) : State :=
  {s with regs := s.regs.write 24 (reg s 27 + reg s 9), pc := s.pc+4}

theorem op8b090378_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 24) (.gpr 27) (.gpr 9) .LSL 0) s = op8b090378 s := by
  evaluateScalar op8b090378
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op9104c318 (s : State) : State :=
  {s with regs := s.regs.write 24 (reg s 24 + 304), pc := s.pc+4}

theorem op9104c318_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 24) (.gpr 24) 304 false) s = op9104c318 s := by
  evaluateScalar op9104c318
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opeb1702bf (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 21) (~~~(reg s 23)) true).2, pc := s.pc+4}

theorem opeb1702bf_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 23) .LSL 0) s = opeb1702bf s := by
  evaluateScalar opeb1702bf
  all_goals try rfl

def op54000622 (s : State) : State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+196} else {s with pc := s.pc+4}

theorem op54000622_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CS 196) s = op54000622 s := by
  evaluateScalar op54000622
  all_goals try rfl

def opf9400319 (s : State) : State :=
  {s with regs := s.regs.write 25 (s.mem.read64 (reg s 24+0)), pc := s.pc+4}

theorem opf9400319_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 24+0) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 25) (.Offset (.gpr 24) 0)) s = opf9400319 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400319
  all_goals try rfl

def opb4000279 (s : State) : State :=
  if (reg s 25 == 0#64) then {s with pc := s.pc+76} else {s with pc := s.pc+4}

theorem opb4000279_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 25) 76) s = opb4000279 s := by
  evaluateScalar opb4000279
  all_goals try rfl

def op8b190369 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 27 + reg s 25), pc := s.pc+4}

theorem op8b190369_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 9) (.gpr 27) (.gpr 25) .LSL 0) s = op8b190369 s := by
  evaluateScalar op8b190369
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opf940052a (s : State) : State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 9+8)), pc := s.pc+4}

theorem opf940052a_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 9+8) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 9) 8)) s = opf940052a s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf940052a
  all_goals try rfl

def opf940092b (s : State) : State :=
  {s with regs := s.regs.write 11 (s.mem.read64 (reg s 9+16)), pc := s.pc+4}

theorem opf940092b_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 9+16) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 9) 16)) s = opf940092b s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf940092b
  all_goals try rfl

def op8b0b014b (s : State) : State :=
  {s with regs := s.regs.write 11 (reg s 10 + reg s 11), pc := s.pc+4}

theorem op8b0b014b_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 11) (.gpr 10) (.gpr 11) .LSL 0) s = op8b0b014b s := by
  evaluateScalar op8b0b014b
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opeb0b02bf (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 21) (~~~(reg s 11)) true).2, pc := s.pc+4}

theorem opeb0b02bf_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 11) .LSL 0) s = opeb0b02bf s := by
  evaluateScalar opeb0b02bf
  all_goals try rfl

def op54000102 (s : State) : State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+32} else {s with pc := s.pc+4}

theorem op54000102_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CS 32) s = op54000102 s := by
  evaluateScalar op54000102
  all_goals try rfl

def opeb0a02bf (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 21) (~~~(reg s 10)) true).2, pc := s.pc+4}

theorem opeb0a02bf_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 10) .LSL 0) s = opeb0a02bf s := by
  evaluateScalar opeb0a02bf
  all_goals try rfl

def op54000103 (s : State) : State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+32} else {s with pc := s.pc+4}

theorem op54000103_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CC 32) s = op54000103 s := by
  evaluateScalar op54000103
  all_goals try rfl

def opeb17017f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 11) (~~~(reg s 23)) true).2, pc := s.pc+4}

theorem opeb17017f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 23) .LSL 0) s = opeb17017f s := by
  evaluateScalar opeb17017f
  all_goals try rfl

def op540004a2 (s : State) : State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+148} else {s with pc := s.pc+4}

theorem op540004a2_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CS 148) s = op540004a2 s := by
  evaluateScalar op540004a2
  all_goals try rfl

def opcb15016c (s : State) : State :=
  {s with regs := s.regs.write 12 (reg s 11 - reg s 21), pc := s.pc+4}

theorem opcb15016c_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 12) (.gpr 11) (.gpr 21) .LSL 0) s = opcb15016c s := by
  evaluateScalar opcb15016c
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op8b0c02d6 (s : State) : State :=
  {s with regs := s.regs.write 22 (reg s 22 + reg s 12), pc := s.pc+4}

theorem op8b0c02d6_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 22) (.gpr 22) (.gpr 12) .LSL 0) s = op8b0c02d6 s := by
  evaluateScalar op8b0c02d6
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opaa0b03f5 (s : State) : State :=
  {s with regs := s.regs.write 21 (reg s 11), pc := s.pc+4}

theorem opaa0b03f5_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 11) .LSL 0) s = opaa0b03f5 s := by
  evaluateScalar opaa0b03f5
  all_goals try rfl

def opaa0903f8 (s : State) : State :=
  {s with regs := s.regs.write 24 (reg s 9), pc := s.pc+4}

theorem opaa0903f8_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 24) .xzr (.gpr 9) .LSL 0) s = opaa0903f8 s := by
  evaluateScalar opaa0903f8
  all_goals try rfl

def op17ffffee (s : State) : State :=
  {s with pc := s.pc+(-72)}

theorem op17ffffee_eq (pr : Program) (s : State) :
    pr.evalInst (.b (-72)) s = op17ffffee s := by
  evaluateScalar op17ffffee
  all_goals try rfl

def opeb0a02ff (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 23) (~~~(reg s 10)) true).2, pc := s.pc+4}

theorem opeb0a02ff_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 23) (.gpr 10) .LSL 0) s = opeb0a02ff s := by
  evaluateScalar opeb0a02ff
  all_goals try rfl

def op9a8a32fa (s : State) : State :=
  {s with regs := s.regs.write 26 (if ConditionHolds .CC s.pstate then reg s 23 else reg s 10), pc := s.pc+4}

theorem op9a8a32fa_eq (pr : Program) (s : State) :
    pr.evalInst (.condSelect .W64 .CSEL (.gpr 26) (.gpr 23) (.gpr 10) .CC) s = op9a8a32fa s := by
  evaluateScalar op9a8a32fa
  all_goals try rfl

def op14000002 (s : State) : State :=
  {s with pc := s.pc+8}

theorem op14000002_eq (pr : Program) (s : State) :
    pr.evalInst (.b 8) s = op14000002 s := by
  evaluateScalar op14000002
  all_goals try rfl

def opaa1703fa (s : State) : State :=
  {s with regs := s.regs.write 26 (reg s 23), pc := s.pc+4}

theorem opaa1703fa_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 26) .xzr (.gpr 23) .LSL 0) s = opaa1703fa s := by
  evaluateScalar opaa1703fa
  all_goals try rfl

def opcb150340 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 26 - reg s 21), pc := s.pc+4}

theorem opcb150340_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 0) (.gpr 26) (.gpr 21) .LSL 0) s = opcb150340 s := by
  evaluateScalar opcb150340
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op91006000 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 0 + 24), pc := s.pc+4}

theorem op91006000_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) (.gpr 0) 24 false) s = op91006000 s := by
  evaluateScalar op91006000
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opf90033e0 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+96) (reg s 0), pc := s.pc+4}

theorem opf90033e0_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+96) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 0) (.Offset .sp 96)) s = opf90033e0 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf90033e0
  all_goals try rfl

def opaa1b03e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 27), pc := s.pc+4}

theorem opaa1b03e0_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 27) .LSL 0) s = opaa1b03e0 s := by
  evaluateScalar opaa1b03e0
  all_goals try rfl

def op910183e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp + 96), pc := s.pc+4}

theorem op910183e1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) s = op910183e1 s := by
  evaluateScalar op910183e1
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op9101a3e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp + 104), pc := s.pc+4}

theorem op9101a3e2_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 104 false) s = op9101a3e2 s := by
  evaluateScalar op9101a3e2
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op97ffcf2d (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-49996)}

theorem op97ffcf2d_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-49996)) s = op97ffcf2d s := by
  evaluateScalar op97ffcf2d
  all_goals try rfl

def opf94037e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+104)), pc := s.pc+4}

theorem opf94037e0_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+104) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 104)) s = opf94037e0 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf94037e0
  all_goals try rfl

def opb4000220 (s : State) : State :=
  if (reg s 0 == 0#64) then {s with pc := s.pc+68} else {s with pc := s.pc+4}

theorem opb4000220_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 0) 68) s = opb4000220 s := by
  evaluateScalar opb4000220
  all_goals try rfl

def op8b000369 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 27 + reg s 0), pc := s.pc+4}

theorem op8b000369_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 9) (.gpr 27) (.gpr 0) .LSL 0) s = op8b000369 s := by
  evaluateScalar op8b000369
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opf9000139 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 9+0) (reg s 25), pc := s.pc+4}

theorem opf9000139_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 9+0) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 25) (.Offset (.gpr 9) 0)) s = opf9000139 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9000139
  all_goals try rfl

def opf9000535 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 9+8) (reg s 21), pc := s.pc+4}

theorem opf9000535_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 9+8) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 21) (.Offset (.gpr 9) 8)) s = opf9000535 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9000535
  all_goals try rfl

def opcb15034a (s : State) : State :=
  {s with regs := s.regs.write 10 (reg s 26 - reg s 21), pc := s.pc+4}

theorem opcb15034a_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 10) (.gpr 26) (.gpr 21) .LSL 0) s = opcb15034a s := by
  evaluateScalar opcb15034a
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opf900092a (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 9+16) (reg s 10), pc := s.pc+4}

theorem opf900092a_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 9+16) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 10) (.Offset (.gpr 9) 16)) s = opf900092a s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf900092a
  all_goals try rfl

def opf9000300 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 24+0) (reg s 0), pc := s.pc+4}

theorem opf9000300_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 24+0) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 0) (.Offset (.gpr 24) 0)) s = opf9000300 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9000300
  all_goals try rfl

def op91006129 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 9 + 24), pc := s.pc+4}

theorem op91006129_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 24 false) s = op91006129 s := by
  evaluateScalar op91006129
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op394002cb (s : State) : State :=
  {s with regs := s.regs.write 11 ((s.mem.read8 (reg s 22)).setWidth 64), pc := s.pc+4}

theorem op394002cb_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 22) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 11) (.Offset (.gpr 22) 0)) s = op394002cb s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op394002cb
  all_goals try rfl

def op3900012b (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 9) ((reg s 11).setWidth 8), pc := s.pc+4}

theorem op3900012b_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 9) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 11) (.Offset (.gpr 9) 0)) s = op3900012b s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op3900012b
  all_goals try rfl

def op910006d6 (s : State) : State :=
  {s with regs := s.regs.write 22 (reg s 22 + 1), pc := s.pc+4}

theorem op910006d6_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 22) (.gpr 22) 1 false) s = op910006d6 s := by
  evaluateScalar op910006d6
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op91000529 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 9 + 1), pc := s.pc+4}

theorem op91000529_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false) s = op91000529 s := by
  evaluateScalar op91000529
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opd100054a (s : State) : State :=
  {s with regs := s.regs.write 10 (reg s 10 - 1), pc := s.pc+4}

theorem opd100054a_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB (.gpr 10) (.gpr 10) 1 false) s = opd100054a s := by
  evaluateScalar opd100054a
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]
  all_goals rw [←BitVec.add_assoc]; rfl

def opb5ffff6a (s : State) : State :=
  if ((reg s 10 == 0#64) != true) then {s with pc := s.pc+(-20)} else {s with pc := s.pc+4}

theorem opb5ffff6a_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 true (.gpr 10) (-20)) s = opb5ffff6a s := by
  evaluateScalar opb5ffff6a
  all_goals try rfl

def opaa1a03f5 (s : State) : State :=
  {s with regs := s.regs.write 21 (reg s 26), pc := s.pc+4}

theorem opaa1a03f5_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 26) .LSL 0) s = opaa1a03f5 s := by
  evaluateScalar opaa1a03f5
  all_goals try rfl

def op17ffffd1 (s : State) : State :=
  {s with pc := s.pc+(-188)}

theorem op17ffffd1_eq (pr : Program) (s : State) :
    pr.evalInst (.b (-188)) s = op17ffffd1 s := by
  evaluateScalar op17ffffd1
  all_goals try rfl

def opd2800029 (s : State) : State :=
  {s with regs := s.regs.write 9 (1), pc := s.pc+4}

theorem opd2800029_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 1 0) s = opd2800029 s := by
  evaluateScalar opd2800029
  all_goals try rfl

def opd2800009 (s : State) : State :=
  {s with regs := s.regs.write 9 (0), pc := s.pc+4}

theorem opd2800009_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 0 0) s = opd2800009 s := by
  evaluateScalar opd2800009
  all_goals try rfl

def opf9000269 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 19+0) (reg s 9), pc := s.pc+4}

theorem opf9000269_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 19+0) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 19) 0)) s = opf9000269 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9000269
  all_goals try rfl

def opd2800000 (s : State) : State :=
  {s with regs := s.regs.write 0 (0), pc := s.pc+4}

theorem opd2800000_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) s = opd2800000 s := by
  evaluateScalar opd2800000
  all_goals try rfl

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

end Quic.SegmentAdd.ARM64
