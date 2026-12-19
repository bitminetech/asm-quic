import Proofs.QuicCryptoOutARM64Decode

namespace Quic.CryptoOut.ARM64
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

def opaa0003f3 (s : State) : State :=
  {s with regs := s.regs.write 19 (reg s 0), pc := s.pc+4}

theorem opaa0003f3_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) s = opaa0003f3 s := by
  evaluateScalar opaa0003f3
  all_goals try rfl

def opaa0103f6 (s : State) : State :=
  {s with regs := s.regs.write 22 (reg s 1), pc := s.pc+4}

theorem opaa0103f6_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 1) .LSL 0) s = opaa0103f6 s := by
  evaluateScalar opaa0103f6
  all_goals try rfl

def opf9400055 (s : State) : State :=
  {s with regs := s.regs.write 21 (s.mem.read64 (reg s 2)), pc := s.pc+4}

theorem opf9400055_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 2) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 21) (.Offset (.gpr 2) 0)) s = opf9400055 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400055
  all_goals try rfl

def op8b150275 (s : State) : State :=
  {s with regs := s.regs.write 21 (reg s 19 + reg s 21), pc := s.pc+4}

theorem op8b150275_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 21) (.gpr 19) (.gpr 21) .LSL 0) s = op8b150275 s := by
  evaluateScalar op8b150275
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opf9400454 (s : State) : State :=
  {s with regs := s.regs.write 20 (s.mem.read64 (reg s 2+8)), pc := s.pc+4}

theorem opf9400454_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 2+8) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 2) 8)) s = opf9400454 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400454
  all_goals try rfl

def op8b140274 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 19 + reg s 20), pc := s.pc+4}

theorem op8b140274_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 20) (.gpr 19) (.gpr 20) .LSL 0) s = op8b140274 s := by
  evaluateScalar op8b140274
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opf9400857 (s : State) : State :=
  {s with regs := s.regs.write 23 (s.mem.read64 (reg s 2+16)), pc := s.pc+4}

theorem opf9400857_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 2+16) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 23) (.Offset (.gpr 2) 16)) s = opf9400857 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400857
  all_goals try rfl

def opf13fc2ff (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 23) (~~~(4080)) true).2, pc := s.pc+4}

theorem opf13fc2ff_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 23) 4080 false) s = opf13fc2ff s := by
  evaluateScalar opf13fc2ff
  all_goals try rfl

def op54000608 (s : State) : State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+192} else {s with pc := s.pc+4}

theorem op54000608_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .HI 192) s = op54000608 s := by
  evaluateScalar op54000608
  all_goals try rfl

def opd283a209 (s : State) : State :=
  {s with regs := s.regs.write 9 (7440), pc := s.pc+4}

theorem opd283a209_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 7440 0) s = opd283a209 s := by
  evaluateScalar opd283a209
  all_goals try rfl

def opcb170129 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 9 - reg s 23), pc := s.pc+4}

theorem opcb170129_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 23) .LSL 0) s = opcb170129 s := by
  evaluateScalar opcb170129
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opf940028a (s : State) : State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 20)), pc := s.pc+4}

theorem opf940028a_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 0)) s = opf940028a s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf940028a
  all_goals try rfl

def opeb09015f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~(reg s 9)) true).2, pc := s.pc+4}

theorem opeb09015f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 9) .LSL 0) s = opeb09015f s := by
  evaluateScalar opeb09015f
  all_goals try rfl

def op54000568 (s : State) : State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+172} else {s with pc := s.pc+4}

theorem op54000568_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .HI 172) s = op54000568 s := by
  evaluateScalar op54000568
  all_goals try rfl

def opf94002a9 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 21)), pc := s.pc+4}

theorem opf94002a9_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 21) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 21) 0)) s = opf94002a9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf94002a9
  all_goals try rfl

def opb50001a9 (s : State) : State :=
  if (reg s 9 == 0#64) != true then {s with pc := s.pc+52} else {s with pc := s.pc+4}

theorem opb50001a9_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 true (.gpr 9) 52) s = opb50001a9 s := by
  evaluateScalar opb50001a9
  all_goals try rfl

def opd281fe09 (s : State) : State :=
  {s with regs := s.regs.write 9 (4080), pc := s.pc+4}

theorem opd281fe09_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 4080 0) s = opd281fe09 s := by
  evaluateScalar opd281fe09
  all_goals try rfl

def opf90033e9 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+96) (reg s 9), pc := s.pc+4}

theorem opf90033e9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+96) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset .sp 96)) s = opf90033e9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf90033e9
  all_goals try rfl

def opaa1303e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 19), pc := s.pc+4}

theorem opaa1303e0_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0) s = opaa1303e0 s := by
  evaluateScalar opaa1303e0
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

def op97ffeae6 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-21608)}

theorem op97ffeae6_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-21608)) s = op97ffeae6 s := by
  evaluateScalar op97ffeae6
  all_goals try rfl

def opf94037e9 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (s.sp+104)), pc := s.pc+4}

theorem opf94037e9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+104) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 104)) s = opf94037e9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf94037e9
  all_goals try rfl

def opb40003e9 (s : State) : State :=
  if (reg s 9 == 0#64) then {s with pc := s.pc+124} else {s with pc := s.pc+4}

theorem opb40003e9_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 9) 124) s = opb40003e9 s := by
  evaluateScalar opb40003e9
  all_goals try rfl

def opf90002a9 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 21) (reg s 9), pc := s.pc+4}

theorem opf90002a9_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 21) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 21) 0)) s = opf90002a9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf90002a9
  all_goals try rfl

def opf90006bf (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 21+8) (0), pc := s.pc+4}

theorem opf90006bf_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 21+8) 8 = true) :
    pr.evalInst (.str .X64 .xzr (.Offset (.gpr 21) 8)) s = opf90006bf s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf90006bf
  all_goals try rfl

def opf9000abf (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 21+16) (0), pc := s.pc+4}

theorem opf9000abf_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 21+16) 8 = true) :
    pr.evalInst (.str .X64 .xzr (.Offset (.gpr 21) 16)) s = opf9000abf s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9000abf
  all_goals try rfl

def op14000006 (s : State) : State :=
  {s with pc := s.pc+24}

theorem op14000006_eq (pr : Program) (s : State) :
    pr.evalInst (.b 24) s = op14000006 s := by
  evaluateScalar op14000006
  all_goals try rfl

def opf94006aa (s : State) : State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 21+8)), pc := s.pc+4}

theorem opf94006aa_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 21+8) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 21) 8)) s = opf94006aa s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf94006aa
  all_goals try rfl

def op54000308 (s : State) : State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+96} else {s with pc := s.pc+4}

theorem op54000308_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .HI 96) s = op54000308 s := by
  evaluateScalar op54000308
  all_goals try rfl

def opf90033f7 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+96) (reg s 23), pc := s.pc+4}

theorem opf90033f7_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+96) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 23) (.Offset .sp 96)) s = opf90033f7 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf90033f7
  all_goals try rfl

def opf90037ff (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+104) (0), pc := s.pc+4}

theorem opf90037ff_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+104) 8 = true) :
    pr.evalInst (.str .X64 .xzr (.Offset .sp 104)) s = opf90037ff s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf90037ff
  all_goals try rfl

def opaa1403e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 20), pc := s.pc+4}

theorem opaa1403e0_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) s = opaa1403e0 s := by
  evaluateScalar opaa1403e0
  all_goals try rfl

def opaa1603e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 22), pc := s.pc+4}

theorem opaa1603e1_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 22) .LSL 0) s = opaa1603e1 s := by
  evaluateScalar opaa1603e1
  all_goals try rfl

def op910183e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp + 96), pc := s.pc+4}

theorem op910183e2_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 96 false) s = op910183e2 s := by
  evaluateScalar op910183e2
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op97fffdc1 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-2300)}

theorem op97fffdc1_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-2300)) s = op97fffdc1 s := by
  evaluateScalar op97fffdc1
  all_goals try rfl

def op8b090269 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 19 + reg s 9), pc := s.pc+4}

theorem op8b090269_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 9) (.gpr 19) (.gpr 9) .LSL 0) s = op8b090269 s := by
  evaluateScalar op8b090269
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op8b0a0129 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 9 + reg s 10), pc := s.pc+4}

theorem op8b0a0129_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) s = op8b0a0129 s := by
  evaluateScalar op8b0a0129
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op8b17014a (s : State) : State :=
  {s with regs := s.regs.write 10 (reg s 10 + reg s 23), pc := s.pc+4}

theorem op8b17014a_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 23) .LSL 0) s = op8b17014a s := by
  evaluateScalar op8b17014a
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def opd280000b (s : State) : State :=
  {s with regs := s.regs.write 11 (0), pc := s.pc+4}

theorem opd280000b_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 11) 0 0) s = opd280000b s := by
  evaluateScalar opd280000b
  all_goals try rfl

def opeb17017f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 11) (~~~(reg s 23)) true).2, pc := s.pc+4}

theorem opeb17017f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 23) .LSL 0) s = opeb17017f s := by
  evaluateScalar opeb17017f
  all_goals try rfl

def op540000a0 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op540000a0_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 20) s = op540000a0 s := by
  evaluateScalar op540000a0
  all_goals try rfl

def op386b6acc (s : State) : State :=
  {s with regs := s.regs.write 12 ((s.mem.read8 (reg s 22+reg s 11)).setWidth 64), pc := s.pc+4}

theorem op386b6acc_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 22+reg s 11) 1 = true) :
    pr.evalInst (.ldr .W32 .B8 false (.gpr 12) (.RegOffset (.gpr 22) (.gpr 11) .UXTX 0)) s = op386b6acc s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op386b6acc
  all_goals try rfl
  all_goals simp [extendVal, *]
  all_goals intro bad; exact False.elim (Bool.noConfusion (h0.symm.trans bad))

def op382b692c (s : State) : State :=
  {s with mem := s.mem.write8 (reg s 9+reg s 11) ((reg s 12).setWidth 8), pc := s.pc+4}

theorem op382b692c_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 9+reg s 11) 1 = true) :
    pr.evalInst (.str .B8 (.gpr 12) (.RegOffset (.gpr 9) (.gpr 11) .UXTX 0)) s = op382b692c s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar op382b692c
  all_goals try rfl
  all_goals simp [extendVal, *]
  all_goals intro bad; exact False.elim (Bool.noConfusion (h0.symm.trans bad))

def op9100056b (s : State) : State :=
  {s with regs := s.regs.write 11 (reg s 11 + 1), pc := s.pc+4}

theorem op9100056b_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 11) (.gpr 11) 1 false) s = op9100056b s := by
  evaluateScalar op9100056b
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm,leftComm,BitVec.add_assoc]

def op17fffffb (s : State) : State :=
  {s with pc := s.pc+(-20)}

theorem op17fffffb_eq (pr : Program) (s : State) :
    pr.evalInst (.b (-20)) s = op17fffffb s := by
  evaluateScalar op17fffffb
  all_goals try rfl

def opf90006aa (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 21+8) (reg s 10), pc := s.pc+4}

theorem opf90006aa_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 21+8) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 10) (.Offset (.gpr 21) 8)) s = opf90006aa s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf90006aa
  all_goals try rfl

def opd2800000 (s : State) : State :=
  {s with regs := s.regs.write 0 (0), pc := s.pc+4}

theorem opd2800000_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) s = opd2800000 s := by
  evaluateScalar opd2800000
  all_goals try rfl

def op14000004 (s : State) : State :=
  {s with pc := s.pc+16}

theorem op14000004_eq (pr : Program) (s : State) :
    pr.evalInst (.b 16) s = op14000004 s := by
  evaluateScalar op14000004
  all_goals try rfl

def opd2800040 (s : State) : State :=
  {s with regs := s.regs.write 0 (2), pc := s.pc+4}

theorem opd2800040_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 2 0) s = opd2800040 s := by
  evaluateScalar opd2800040
  all_goals try rfl

def op14000002 (s : State) : State :=
  {s with pc := s.pc+8}

theorem op14000002_eq (pr : Program) (s : State) :
    pr.evalInst (.b 8) s = op14000002 s := by
  evaluateScalar op14000002
  all_goals try rfl

def opd2800020 (s : State) : State :=
  {s with regs := s.regs.write 0 (1), pc := s.pc+4}

theorem opd2800020_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 1 0) s = opd2800020 s := by
  evaluateScalar opd2800020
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

end Quic.CryptoOut.ARM64
