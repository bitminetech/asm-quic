import Proofs.QuicOnStreamWriteARM64Decode

namespace Quic.OnStreamWrite.ARM64
open Quic.Baseline
open Arm64

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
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

def opaa0103f3 (s : State) : State :=
  {s with regs := s.regs.write 19 (reg s 1), pc := s.pc+4}

theorem opaa0103f3_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 1) .LSL 0) s = opaa0103f3 s := by
  evaluateScalar opaa0103f3
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa0003f7 (s : State) : State :=
  {s with regs := s.regs.write 23 (reg s 0), pc := s.pc+4}

theorem opaa0003f7_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 23) .xzr (.gpr 0) .LSL 0) s = opaa0003f7 s := by
  evaluateScalar opaa0003f7
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op91004001 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 0 + 16), pc := s.pc+4}

theorem op91004001_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 0) 16 false) s = op91004001 s := by
  evaluateScalar op91004001
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa1303e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 19), pc := s.pc+4}

theorem opaa1303e0_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0) s = opaa1303e0 s := by
  evaluateScalar opaa1303e0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910103e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp + 64), pc := s.pc+4}

theorem op910103e2_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 64 false) s = op910103e2 s := by
  evaluateScalar op910103e2
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffd32a (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-45912)}

theorem op97ffd32a_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-45912)) s = op97ffd32a s := by
  evaluateScalar op97ffd32a
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf94023e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+64)), pc := s.pc+4}

theorem opf94023e0_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+64) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 64)) s = opf94023e0 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf94023e0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opb40006c0 (s : State) : State :=
  if (reg s 0 == 0#64) then {s with pc := s.pc+216} else {s with pc := s.pc+4}

theorem opb40006c0_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 0) 216) s = opb40006c0 s := by
  evaluateScalar opb40006c0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b000274 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 19 + reg s 0), pc := s.pc+4}

theorem op8b000274_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 20) (.gpr 19) (.gpr 0) .LSL 0) s = op8b000274 s := by
  evaluateScalar op8b000274
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9401a89 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+48)), pc := s.pc+4}

theorem opf9401a89_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+48) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 48)) s = opf9401a89 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9401a89
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd281020a (s : State) : State :=
  {s with regs := s.regs.write 10 (2064), pc := s.pc+4}

theorem opd281020a_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 10) 2064 0) s = opd281020a s := by
  evaluateScalar opd281020a
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opea0a013f (s : State) : State :=
  {s with pstate := {n := (reg s 9 &&& reg s 10).msb, z := ((reg s 9 &&& reg s 10) == 0), c := false, v := false}, pc := s.pc+4}

theorem opea0a013f_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ANDS .xzr (.gpr 9) (.gpr 10) .LSL 0) s = opea0a013f s := by
  evaluateScalar opea0a013f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op54000621 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+196} else {s with pc := s.pc+4}

theorem op54000621_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 196) s = op54000621 s := by
  evaluateScalar op54000621
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9400ef8 (s : State) : State :=
  {s with regs := s.regs.write 24 (s.mem.read64 (reg s 23+24)), pc := s.pc+4}

theorem opf9400ef8_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 23+24) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 24) (.Offset (.gpr 23) 24)) s = opf9400ef8 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400ef8
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opb40005f8 (s : State) : State :=
  if (reg s 24 == 0#64) then {s with pc := s.pc+188} else {s with pc := s.pc+4}

theorem opb40005f8_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 24) 188) s = opb40005f8 s := by
  evaluateScalar opb40005f8
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9403289 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+96)), pc := s.pc+4}

theorem opf9403289_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+96) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 96)) s = opf9403289 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9403289
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op92f8000b (s : State) : State :=
  {s with regs := s.regs.write 11 (4611686018427387903), pc := s.pc+4}

theorem op92f8000b_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVN (.gpr 11) 49152 48) s = op92f8000b s := by
  evaluateScalar op92f8000b
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opcb09016b (s : State) : State :=
  {s with regs := s.regs.write 11 (reg s 11 - reg s 9), pc := s.pc+4}

theorem opcb09016b_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 11) (.gpr 11) (.gpr 9) .LSL 0) s = opcb09016b s := by
  evaluateScalar opcb09016b
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opeb0b031f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 24) (~~~(reg s 11)) true).2, pc := s.pc+4}

theorem opeb0b031f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 24) (.gpr 11) .LSL 0) s = opeb0b031f s := by
  evaluateScalar opeb0b031f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op540004a8 (s : State) : State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+148} else {s with pc := s.pc+4}

theorem op540004a8_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .HI 148) s = op540004a8 s := by
  evaluateScalar op540004a8
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9402e8a (s : State) : State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 20+88)), pc := s.pc+4}

theorem opf9402e8a_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+88) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 88)) s = opf9402e8a s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9402e8a
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opcb0a0129 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 9 - reg s 10), pc := s.pc+4}

theorem opcb0a0129_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) s = opcb0a0129 s := by
  evaluateScalar opcb0a0129
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b180129 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 9 + reg s 24), pc := s.pc+4}

theorem op8b180129_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 9) (.gpr 9) (.gpr 24) .LSL 0) s = op8b180129 s := by
  evaluateScalar op8b180129
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9404a6a (s : State) : State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 19+144)), pc := s.pc+4}

theorem opf9404a6a_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+144) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 19) 144)) s = opf9404a6a s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9404a6a
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opeb0a013f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~(reg s 10)) true).2, pc := s.pc+4}

theorem opeb0a013f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0) s = opeb0a013f s := by
  evaluateScalar opeb0a013f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op540003e8 (s : State) : State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+124} else {s with pc := s.pc+4}

theorem op540003e8_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .HI 124) s = op540003e8 s := by
  evaluateScalar op540003e8
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op91004300 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 24 + 16), pc := s.pc+4}

theorem op91004300_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) (.gpr 24) 16 false) s = op91004300 s := by
  evaluateScalar op91004300
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9002be0 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+80) (reg s 0), pc := s.pc+4}

theorem opf9002be0_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+80) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 0) (.Offset .sp 80)) s = opf9002be0 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf9002be0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910143e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp + 80), pc := s.pc+4}

theorem op910143e1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 80 false) s = op910143e1 s := by
  evaluateScalar op910143e1
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910163e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp + 88), pc := s.pc+4}

theorem op910163e2_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 88 false) s = op910163e2 s := by
  evaluateScalar op910163e2
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffd1d4 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-47280)}

theorem op97ffd1d4_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-47280)) s = op97ffd1d4 s := by
  evaluateScalar op97ffd1d4
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9402fe0 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+88)), pc := s.pc+4}

theorem opf9402fe0_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+88) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 88)) s = opf9402fe0 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf9402fe0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opb40002e0 (s : State) : State :=
  if (reg s 0 == 0#64) then {s with pc := s.pc+92} else {s with pc := s.pc+4}

theorem opb40002e0_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 0) 92) s = opb40002e0 s := by
  evaluateScalar opb40002e0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa0003f5 (s : State) : State :=
  {s with regs := s.regs.write 21 (reg s 0), pc := s.pc+4}

theorem opaa0003f5_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 0) .LSL 0) s = opaa0003f5 s := by
  evaluateScalar opaa0003f5
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b150276 (s : State) : State :=
  {s with regs := s.regs.write 22 (reg s 19 + reg s 21), pc := s.pc+4}

theorem op8b150276_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 22) (.gpr 19) (.gpr 21) .LSL 0) s = op8b150276 s := by
  evaluateScalar op8b150276
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf90002df (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 22+0) (0), pc := s.pc+4}

theorem opf90002df_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 22+0) 8 = true) :
    pr.evalInst (.str .X64 .xzr (.Offset (.gpr 22) 0)) s = opf90002df s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf90002df
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf90006d8 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 22+8) (reg s 24), pc := s.pc+4}

theorem opf90006d8_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 22+8) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 24) (.Offset (.gpr 22) 8)) s = opf90006d8 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf90006d8
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910042c0 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 22 + 16), pc := s.pc+4}

theorem op910042c0_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) (.gpr 22) 16 false) s = op910042c0 s := by
  evaluateScalar op910042c0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910082e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 23 + 32), pc := s.pc+4}

theorem op910082e1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 32 false) s = op910082e1 s := by
  evaluateScalar op910082e1
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9002bf8 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+80) (reg s 24), pc := s.pc+4}

theorem opf9002bf8_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+80) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 24) (.Offset .sp 80)) s = opf9002bf8 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf9002bf8
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910143e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp + 80), pc := s.pc+4}

theorem op910143e2_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 80 false) s = op910143e2 s := by
  evaluateScalar op910143e2
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffd199 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-47516)}

theorem op97ffd199_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-47516)) s = op97ffd199 s := by
  evaluateScalar op97ffd199
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9402a89 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+80)), pc := s.pc+4}

theorem opf9402a89_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+80) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 80)) s = opf9402a89 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9402a89
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opb4000089 (s : State) : State :=
  if (reg s 9 == 0#64) then {s with pc := s.pc+16} else {s with pc := s.pc+4}

theorem opb4000089_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 9) 16) s = opb4000089 s := by
  evaluateScalar opb4000089
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b090269 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 19 + reg s 9), pc := s.pc+4}

theorem op8b090269_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 9) (.gpr 19) (.gpr 9) .LSL 0) s = op8b090269 s := by
  evaluateScalar op8b090269
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9000135 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 9+0) (reg s 21), pc := s.pc+4}

theorem opf9000135_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 9+0) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 21) (.Offset (.gpr 9) 0)) s = opf9000135 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9000135
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op14000004 (s : State) : State :=
  {s with pc := s.pc+16}

theorem op14000004_eq (pr : Program) (s : State) :
    pr.evalInst (.b 16) s = op14000004 s := by
  evaluateScalar op14000004
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9002695 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 20+72) (reg s 21), pc := s.pc+4}

theorem opf9002695_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 20+72) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 21) (.Offset (.gpr 20) 72)) s = opf9002695 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9002695
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9002e89 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 20+88) (reg s 9), pc := s.pc+4}

theorem opf9002e89_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 20+88) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 20) 88)) s = opf9002e89 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9002e89
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9002a95 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 20+80) (reg s 21), pc := s.pc+4}

theorem opf9002a95_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 20+80) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 21) (.Offset (.gpr 20) 80)) s = opf9002a95 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9002a95
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9003289 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 20+96) (reg s 9), pc := s.pc+4}

theorem opf9003289_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 20+96) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 20) 96)) s = opf9003289 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9003289
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op14000006 (s : State) : State :=
  {s with pc := s.pc+24}

theorem op14000006_eq (pr : Program) (s : State) :
    pr.evalInst (.b 24) s = op14000006 s := by
  evaluateScalar op14000006
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910103e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp + 64), pc := s.pc+4}

theorem op910103e1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 64 false) s = op910103e1 s := by
  evaluateScalar op910103e1
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910123e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp + 72), pc := s.pc+4}

theorem op910123e2_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 72 false) s = op910123e2 s := by
  evaluateScalar op910123e2
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf900005f (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 2+0) (0), pc := s.pc+4}

theorem opf900005f_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 2+0) 8 = true) :
    pr.evalInst (.str .X64 .xzr (.Offset (.gpr 2) 0)) s = opf900005f s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf900005f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9400003f (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+252}

theorem op9400003f_eq (pr : Program) (s : State) :
    pr.evalInst (.bl 252) s = op9400003f s := by
  evaluateScalar op9400003f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd2800000 (s : State) : State :=
  {s with regs := s.regs.write 0 (0), pc := s.pc+4}

theorem opd2800000_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) s = opd2800000 s := by
  evaluateScalar opd2800000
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

end Quic.OnStreamWrite.ARM64
