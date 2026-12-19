import Proofs.QuicOnLossTimerARM64Decode

namespace Quic.OnLossTimer.ARM64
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

def opa9b87bfd (s : State) : State :=
  {s with sp := s.sp-128, mem := (s.mem.write64 (s.sp-128) (reg s 29)).write64 (s.sp-128+8) (reg s 30), pc := s.pc+4}

theorem opa9b87bfd_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp-128) 8 = true)
    (h2 : s.mem.canWrite (s.sp-128+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-128))) s = opa9b87bfd s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa9b87bfd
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

def opaa0003f8 (s : State) : State :=
  {s with regs := s.regs.write 24 (reg s 0), pc := s.pc+4}

theorem opaa0003f8_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 24) .xzr (.gpr 0) .LSL 0) s = opaa0003f8 s := by
  evaluateScalar opaa0003f8
  all_goals try rfl

def opf9400033 (s : State) : State :=
  {s with regs := s.regs.write 19 (s.mem.read64 (reg s 1)), pc := s.pc+4}

theorem opf9400033_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 1) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 19) (.Offset (.gpr 1) 0)) s = opf9400033 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400033
  all_goals try rfl

def op8b130313 (s : State) : State :=
  {s with regs := s.regs.write 19 (reg s 24 + reg s 19), pc := s.pc+4}

theorem op8b130313_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 19) (.gpr 24) (.gpr 19) .LSL 0) s = op8b130313 s := by
  evaluateScalar op8b130313
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op92800015 (s : State) : State :=
  {s with regs := s.regs.write 21 (-1), pc := s.pc+4}

theorem op92800015_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVN (.gpr 21) 0 0) s = op92800015 s := by
  evaluateScalar op92800015
  all_goals try rfl

def opd2800014 (s : State) : State :=
  {s with regs := s.regs.write 20 (0), pc := s.pc+4}

theorem opd2800014_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 20) 0 0) s = opd2800014 s := by
  evaluateScalar opd2800014
  all_goals try rfl

def opaa1403e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 20), pc := s.pc+4}

theorem opaa1403e1_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 20) .LSL 0) s = opaa1403e1 s := by
  evaluateScalar opaa1403e1
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9003be1 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+112) (reg s 1), pc := s.pc+4}

theorem opf9003be1_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+112) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 1) (.Offset .sp 112)) s = opf9003be1 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf9003be1
  all_goals try rfl

def op9101c3e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.sp + 112), pc := s.pc+4}

theorem op9101c3e0_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) .sp 112 false) s = op9101c3e0 s := by
  evaluateScalar op9101c3e0
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op9101e3e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp + 120), pc := s.pc+4}

theorem op9101e3e1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 120 false) s = op9101e3e1 s := by
  evaluateScalar op9101e3e1
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op97fff9f6 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-6184)}

theorem op97fff9f6_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-6184)) s = op97fff9f6 s := by
  evaluateScalar op97fff9f6
  all_goals try rfl

def opf9403fe0 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+120)), pc := s.pc+4}

theorem opf9403fe0_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+120) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 120)) s = opf9403fe0 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf9403fe0
  all_goals try rfl

def op8b000260 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 19 + reg s 0), pc := s.pc+4}

theorem op8b000260_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 0) (.gpr 19) (.gpr 0) .LSL 0) s = op8b000260 s := by
  evaluateScalar op8b000260
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opf9401c09 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 0+56)), pc := s.pc+4}

theorem opf9401c09_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 0+56) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 56)) s = opf9401c09 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9401c09
  all_goals try rfl

def opeb15013f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~(reg s 21)) true).2, pc := s.pc+4}

theorem opeb15013f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 21) .LSL 0) s = opeb15013f s := by
  evaluateScalar opeb15013f
  all_goals try rfl

def op54000062 (s : State) : State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+12} else {s with pc := s.pc+4}

theorem op54000062_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CS 12) s = op54000062 s := by
  evaluateScalar op54000062
  all_goals try rfl

def opaa0903f5 (s : State) : State :=
  {s with regs := s.regs.write 21 (reg s 9), pc := s.pc+4}

theorem opaa0903f5_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 9) .LSL 0) s = opaa0903f5 s := by
  evaluateScalar opaa0903f5
  all_goals try rfl

def opaa1403f6 (s : State) : State :=
  {s with regs := s.regs.write 22 (reg s 20), pc := s.pc+4}

theorem opaa1403f6_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 20) .LSL 0) s = opaa1403f6 s := by
  evaluateScalar opaa1403f6
  all_goals try rfl

def op91000694 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 20 + 1), pc := s.pc+4}

theorem op91000694_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 20) (.gpr 20) 1 false) s = op91000694 s := by
  evaluateScalar op91000694
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opf1000e9f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 20) (~~~(3)) true).2, pc := s.pc+4}

theorem opf1000e9f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 20) 3 false) s = opf1000e9f s := by
  evaluateScalar opf1000e9f
  all_goals try rfl

def op54fffe43 (s : State) : State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+(-56)} else {s with pc := s.pc+4}

theorem op54fffe43_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CC (-56)) s = op54fffe43 s := by
  evaluateScalar op54fffe43
  all_goals try rfl

def opb10006bf (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 21) 1 false).2, pc := s.pc+4}

theorem opb10006bf_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADDS .xzr (.gpr 21) 1 false) s = opb10006bf s := by
  evaluateScalar opb10006bf
  all_goals try rfl

def op540001c0 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+56} else {s with pc := s.pc+4}

theorem op540001c0_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 56) s = op540001c0 s := by
  evaluateScalar op540001c0
  all_goals try rfl

def opcb180269 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 19 - reg s 24), pc := s.pc+4}

theorem opcb180269_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 9) (.gpr 19) (.gpr 24) .LSL 0) s = opcb180269 s := by
  evaluateScalar opcb180269
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opa9065be9 (s : State) : State :=
  {s with mem := (s.mem.write64 (s.sp+96) (reg s 9)).write64 (s.sp+96+8) (reg s 22), pc := s.pc+4}

theorem opa9065be9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+96) 8 = true)
    (h2 : s.mem.canWrite (s.sp+96+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 9) (.gpr 22) (.Offset .sp 96)) s = opa9065be9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa9065be9
  all_goals try rfl

def opaa1803e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 24), pc := s.pc+4}

theorem opaa1803e0_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 24) .LSL 0) s = opaa1803e0 s := by
  evaluateScalar opaa1803e0
  all_goals try rfl

def op910183e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp + 96), pc := s.pc+4}

theorem op910183e1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) s = op910183e1 s := by
  evaluateScalar op910183e1
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op97fffe99 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-1436)}

theorem op97fffe99_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-1436)) s = op97fffe99 s := by
  evaluateScalar op97fffe99
  all_goals try rfl

def op91226260 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 19 + 2200), pc := s.pc+4}

theorem op91226260_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) (.gpr 19) 2200 false) s = op91226260 s := by
  evaluateScalar op91226260
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opf9444a61 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.mem.read64 (reg s 19+2192)), pc := s.pc+4}

theorem opf9444a61_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+2192) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 19) 2192)) s = opf9444a61 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9444a61
  all_goals try rfl

def op8b010301 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 24 + reg s 1), pc := s.pc+4}

theorem op8b010301_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 1) (.gpr 24) (.gpr 1) .LSL 0) s = op8b010301 s := by
  evaluateScalar op8b010301
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op97fffc8d (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-3532)}

theorem op97fffc8d_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-3532)) s = op97fffc8d s := by
  evaluateScalar op97fffc8d
  all_goals try rfl

def opaa1303e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 19), pc := s.pc+4}

theorem opaa1303e0_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0) s = opaa1303e0 s := by
  evaluateScalar opaa1303e0
  all_goals try rfl

def op91034301 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 24 + 208), pc := s.pc+4}

theorem op91034301_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 24) 208 false) s = op91034301 s := by
  evaluateScalar op91034301
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op97ffff66 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-616)}

theorem op97ffff66_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-616)) s = op97ffff66 s := by
  evaluateScalar op97ffff66
  all_goals try rfl

def op14000055 (s : State) : State :=
  {s with pc := s.pc+340}

theorem op14000055_eq (pr : Program) (s : State) :
    pr.evalInst (.b 340) s = op14000055 s := by
  evaluateScalar op14000055
  all_goals try rfl

def op92800016 (s : State) : State :=
  {s with regs := s.regs.write 22 (-1), pc := s.pc+4}

theorem op92800016_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVN (.gpr 22) 0 0) s = op92800016 s := by
  evaluateScalar op92800016
  all_goals try rfl

def op97fff9d6 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-6312)}

theorem op97fff9d6_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-6312)) s = op97fff9d6 s := by
  evaluateScalar op97fff9d6
  all_goals try rfl

def opaa0003f7 (s : State) : State :=
  {s with regs := s.regs.write 23 (reg s 0), pc := s.pc+4}

theorem opaa0003f7_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 23) .xzr (.gpr 0) .LSL 0) s = opaa0003f7 s := by
  evaluateScalar opaa0003f7
  all_goals try rfl

def opf940f6e9 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 23+488)), pc := s.pc+4}

theorem opf940f6e9_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 23+488) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 23) 488)) s = opf940f6e9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf940f6e9
  all_goals try rfl

def opb4000349 (s : State) : State :=
  if (reg s 9 == 0#64) then {s with pc := s.pc+104} else {s with pc := s.pc+4}

theorem opb4000349_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 9) 104) s = opb4000349 s := by
  evaluateScalar opb4000349
  all_goals try rfl

def opf1000a9f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 20) (~~~(2)) true).2, pc := s.pc+4}

theorem opf1000a9f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 20) 2 false) s = opf1000a9f s := by
  evaluateScalar opf1000a9f
  all_goals try rfl

def op54000081 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+16} else {s with pc := s.pc+4}

theorem op54000081_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 16) s = op54000081 s := by
  evaluateScalar op54000081
  all_goals try rfl

def opf9402669 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+72)), pc := s.pc+4}

theorem opf9402669_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+72) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 72)) s = opf9402669 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9402669
  all_goals try rfl

def opf27d013f (s : State) : State :=
  {s with pstate := {n := (reg s 9 &&& 8#64).msb, z := ((reg s 9 &&& 8#64) == 0), c := false, v := false}, pc := s.pc+4}

theorem opf27d013f_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 9) 8) s = opf27d013f s := by
  evaluateScalar opf27d013f
  all_goals try rfl

def op540002a0 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+84} else {s with pc := s.pc+4}

theorem op540002a0_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 84) s = op540002a0 s := by
  evaluateScalar op540002a0
  all_goals try rfl

def opf90033e1 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+96) (reg s 1), pc := s.pc+4}

theorem opf90033e1_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+96) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 1) (.Offset .sp 96)) s = opf90033e1 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf90033e1
  all_goals try rfl

def op9101a3e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp + 104), pc := s.pc+4}

theorem op9101a3e2_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 104 false) s = op9101a3e2 s := by
  evaluateScalar op9101a3e2
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op97fffa2a (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-5976)}

theorem op97fffa2a_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-5976)) s = op97fffa2a s := by
  evaluateScalar op97fffa2a
  all_goals try rfl

def opb5000060 (s : State) : State :=
  if (reg s 0 == 0#64) != true then {s with pc := s.pc+12} else {s with pc := s.pc+4}

theorem opb5000060_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 true (.gpr 0) 12) s = opb5000060 s := by
  evaluateScalar opb5000060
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

def op14000002 (s : State) : State :=
  {s with pc := s.pc+8}

theorem op14000002_eq (pr : Program) (s : State) :
    pr.evalInst (.b 8) s = op14000002 s := by
  evaluateScalar op14000002
  all_goals try rfl

def op92800000 (s : State) : State :=
  {s with regs := s.regs.write 0 (-1), pc := s.pc+4}

theorem op92800000_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVN (.gpr 0) 0 0) s = op92800000 s := by
  evaluateScalar op92800000
  all_goals try rfl

def opf94022e9 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 23+64)), pc := s.pc+4}

theorem opf94022e9_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 23+64) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 23) 64)) s = opf94022e9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf94022e9
  all_goals try rfl

def opab000129 (s : State) : State :=
  {s with regs := s.regs.write 9 (AddWithCarry64 (reg s 9) (reg s 0) false).1, pstate := (AddWithCarry64 (reg s 9) (reg s 0) false).2, pc := s.pc+4}

theorem opab000129_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADDS (.gpr 9) (.gpr 9) (.gpr 0) .LSL 0) s = opab000129 s := by
  evaluateScalar opab000129
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opb100053f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 9) 1 false).2, pc := s.pc+4}

theorem opb100053f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADDS .xzr (.gpr 9) 1 false) s = opb100053f s := by
  evaluateScalar opb100053f
  all_goals try rfl

def op54000041 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+8} else {s with pc := s.pc+4}

theorem op54000041_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 8) s = op54000041 s := by
  evaluateScalar op54000041
  all_goals try rfl

def op92800029 (s : State) : State :=
  {s with regs := s.regs.write 9 (-2), pc := s.pc+4}

theorem op92800029_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVN (.gpr 9) 1 0) s = op92800029 s := by
  evaluateScalar op92800029
  all_goals try rfl

def op54fffb63 (s : State) : State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+(-148)} else {s with pc := s.pc+4}

theorem op54fffb63_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CC (-148)) s = op54fffb63 s := by
  evaluateScalar op54fffb63
  all_goals try rfl

def opb10006df (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 22) 1 false).2, pc := s.pc+4}

theorem opb10006df_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADDS .xzr (.gpr 22) 1 false) s = opb10006df s := by
  evaluateScalar opb10006df
  all_goals try rfl

def op540001e1 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+60} else {s with pc := s.pc+4}

theorem op540001e1_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 60) s = op540001e1 s := by
  evaluateScalar op540001e1
  all_goals try rfl

def opd2800016 (s : State) : State :=
  {s with regs := s.regs.write 22 (0), pc := s.pc+4}

theorem opd2800016_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 22) 0 0) s = opd2800016 s := by
  evaluateScalar opd2800016
  all_goals try rfl

def opd2800021 (s : State) : State :=
  {s with regs := s.regs.write 1 (1), pc := s.pc+4}

theorem opd2800021_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 1) 1 0) s = opd2800021 s := by
  evaluateScalar opd2800021
  all_goals try rfl

def op97fff9ad (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-6476)}

theorem op97fff9ad_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-6476)) s = op97fff9ad s := by
  evaluateScalar op97fff9ad
  all_goals try rfl

def opf9400009 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 0)), pc := s.pc+4}

theorem opf9400009_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 0) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 0)) s = opf9400009 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400009
  all_goals try rfl

def opf27f013f (s : State) : State :=
  {s with pstate := {n := (reg s 9 &&& 2#64).msb, z := ((reg s 9 &&& 2#64) == 0), c := false, v := false}, pc := s.pc+4}

theorem opf27f013f_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 9) 2) s = opf27f013f s := by
  evaluateScalar opf27f013f
  all_goals try rfl

def op54000080 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+16} else {s with pc := s.pc+4}

theorem op54000080_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 16) s = op54000080 s := by
  evaluateScalar op54000080
  all_goals try rfl

def opf27e013f (s : State) : State :=
  {s with pstate := {n := (reg s 9 &&& 4#64).msb, z := ((reg s 9 &&& 4#64) == 0), c := false, v := false}, pc := s.pc+4}

theorem opf27e013f_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 9) 4) s = opf27e013f s := by
  evaluateScalar opf27e013f
  all_goals try rfl

def opd2800036 (s : State) : State :=
  {s with regs := s.regs.write 22 (1), pc := s.pc+4}

theorem opd2800036_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 22) 1 0) s = opd2800036 s := by
  evaluateScalar opd2800036
  all_goals try rfl

def opaa1603e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 22), pc := s.pc+4}

theorem opaa1603e1_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 22) .LSL 0) s = opaa1603e1 s := by
  evaluateScalar opaa1603e1
  all_goals try rfl

def op97fff9a0 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-6528)}

theorem op97fff9a0_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-6528)) s = op97fff9a0 s := by
  evaluateScalar op97fff9a0
  all_goals try rfl

def opf94002e9 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 23)), pc := s.pc+4}

theorem opf94002e9_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 23) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 23) 0)) s = opf94002e9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf94002e9
  all_goals try rfl

def opb27d0129 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 9 ||| 8#64), pc := s.pc+4}

theorem opb27d0129_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ORR (.gpr 9) (.gpr 9) 8) s = opb27d0129 s := by
  evaluateScalar opb27d0129
  all_goals try rfl

def opf90002e9 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 23) (reg s 9), pc := s.pc+4}

theorem opf90002e9_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 23) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 23) 0)) s = opf90002e9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf90002e9
  all_goals try rfl

def opf1000adf (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 22) (~~~(2)) true).2, pc := s.pc+4}

theorem opf1000adf_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 22) 2 false) s = opf1000adf s := by
  evaluateScalar opf1000adf
  all_goals try rfl

def op54000120 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+36} else {s with pc := s.pc+4}

theorem op54000120_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 36) s = op54000120 s := by
  evaluateScalar op54000120
  all_goals try rfl

def op9101c3e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp + 112), pc := s.pc+4}

theorem op9101c3e2_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 112 false) s = op9101c3e2 s := by
  evaluateScalar op9101c3e2
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op94000012 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+72}

theorem op94000012_eq (pr : Program) (s : State) :
    pr.evalInst (.bl 72) s = op94000012 s := by
  evaluateScalar op94000012
  all_goals try rfl

def opf9403be9 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (s.sp+112)), pc := s.pc+4}

theorem opf9403be9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+112) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 112)) s = opf9403be9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf9403be9
  all_goals try rfl

def opf900c2e9 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 23+384) (reg s 9), pc := s.pc+4}

theorem opf900c2e9_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 23+384) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 23) 384)) s = opf900c2e9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf900c2e9
  all_goals try rfl

def opf9447e69 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+2296)), pc := s.pc+4}

theorem opf9447e69_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+2296) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 2296)) s = opf9447e69 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9447e69
  all_goals try rfl

def opb1000529 (s : State) : State :=
  {s with regs := s.regs.write 9 (AddWithCarry64 (reg s 9) (1) false).1, pstate := (AddWithCarry64 (reg s 9) (1) false).2, pc := s.pc+4}

theorem opb1000529_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADDS (.gpr 9) (.gpr 9) 1 false) s = opb1000529 s := by
  evaluateScalar opb1000529
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op54000042 (s : State) : State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+8} else {s with pc := s.pc+4}

theorem op54000042_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .CS 8) s = op54000042 s := by
  evaluateScalar op54000042
  all_goals try rfl

def opf9047e69 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 19+2296) (reg s 9), pc := s.pc+4}

theorem opf9047e69_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 19+2296) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 19) 2296)) s = opf9047e69 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9047e69
  all_goals try rfl

def op97ffff11 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-956)}

theorem op97ffff11_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-956)) s = op97ffff11 s := by
  evaluateScalar op97ffff11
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

def opa8c87bfd (s : State) : State :=
  {s with sp := s.sp+128, regs := (s.regs.write 29 (s.mem.read64 (s.sp))).write 30 (s.mem.read64 (s.sp+8)), pc := s.pc+4}

theorem opa8c87bfd_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp) 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 128)) s = opa8c87bfd s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa8c87bfd
  all_goals try rfl

def opd65f03c0 (s : State) : State :=
  {s with pc := reg s 30}

theorem opd65f03c0_eq (pr : Program) (s : State) :
    pr.evalInst (.ret (.gpr 30)) s = opd65f03c0 s := by
  evaluateScalar opd65f03c0
  all_goals try rfl

end Quic.OnLossTimer.ARM64
