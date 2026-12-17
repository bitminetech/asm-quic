import Proofs.QuicOnOpenStreamARM64Decode

namespace Quic.OnOpenStream.ARM64
open Quic.Baseline
open Arm64

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, *]))

def opa9b77bfd (s : State) : State :=
  {s with sp := s.sp-144, mem := (s.mem.write64 (s.sp-144) (reg s 29)).write64 (s.sp-144+8) (reg s 30), pc := s.pc+4}

theorem opa9b77bfd_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp-144) 8 = true)
    (h2 : s.mem.canWrite (s.sp-144+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-144))) s = opa9b77bfd s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa9b77bfd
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

def opaa0003f7 (s : State) : State :=
  {s with regs := s.regs.write 23 (reg s 0), pc := s.pc+4}

theorem opaa0003f7_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 23) .xzr (.gpr 0) .LSL 0) s = opaa0003f7 s := by
  evaluateScalar opaa0003f7
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa0103f4 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 1), pc := s.pc+4}

theorem opaa0103f4_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0) s = opaa0103f4 s := by
  evaluateScalar opaa0103f4
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa0203f5 (s : State) : State :=
  {s with regs := s.regs.write 21 (reg s 2), pc := s.pc+4}

theorem opaa0203f5_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 2) .LSL 0) s = opaa0203f5 s := by
  evaluateScalar opaa0203f5
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op91004001 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 0 + 16), pc := s.pc+4}

theorem op91004001_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 0) 16 false) s = op91004001 s := by
  evaluateScalar op91004001
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa1403e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 20), pc := s.pc+4}

theorem opaa1403e0_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) s = opaa1403e0 s := by
  evaluateScalar opaa1403e0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910103e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp + 64), pc := s.pc+4}

theorem op910103e2_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 64 false) s = op910103e2 s := by
  evaluateScalar op910103e2
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffd34d (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-45772)}

theorem op97ffd34d_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-45772)) s = op97ffd34d s := by
  evaluateScalar op97ffd34d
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

def opb4000220 (s : State) : State :=
  if (reg s 0 == 0#64) then {s with pc := s.pc+68} else {s with pc := s.pc+4}

theorem opb4000220_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 0) 68) s = opb4000220 s := by
  evaluateScalar opb4000220
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b000293 (s : State) : State :=
  {s with regs := s.regs.write 19 (reg s 20 + reg s 0), pc := s.pc+4}

theorem op8b000293_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 19) (.gpr 20) (.gpr 0) .LSL 0) s = op8b000293 s := by
  evaluateScalar op8b000293
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9400669 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+8)), pc := s.pc+4}

theorem opf9400669_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+8) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) s = opf9400669 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400669
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf100093f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~2#64) true).2, pc := s.pc+4}

theorem opf100093f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 9) 2 false) s = opf100093f s := by
  evaluateScalar opf100093f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op540001a1 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+52} else {s with pc := s.pc+4}

theorem op540001a1_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 52) s = op540001a1 s := by
  evaluateScalar op540001a1
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op92800009 (s : State) : State :=
  {s with regs := s.regs.write 9 (-1), pc := s.pc+4}

theorem op92800009_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVN (.gpr 9) 0 0) s = op92800009 s := by
  evaluateScalar op92800009
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9400eea (s : State) : State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 23+24)), pc := s.pc+4}

theorem opf9400eea_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 23+24) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 23) 24)) s = opf9400eea s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400eea
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf90027e9 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+72) (reg s 9), pc := s.pc+4}

theorem opf90027e9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+72) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset .sp 72)) s = opf90027e9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf90027e9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9002bea (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+80) (reg s 10), pc := s.pc+4}

theorem opf9002bea_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+80) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 10) (.Offset .sp 80)) s = opf9002bea s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf9002bea
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910103e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp + 64), pc := s.pc+4}

theorem op910103e1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 64 false) s = op910103e1 s := by
  evaluateScalar op910103e1
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffff28 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-864)}

theorem op97ffff28_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-864)) s = op97ffff28 s := by
  evaluateScalar op97ffff28
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opb50000a0 (s : State) : State :=
  if ((reg s 0 == 0#64) != true) then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem opb50000a0_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 true (.gpr 0) 20) s = opb50000a0 s := by
  evaluateScalar opb50000a0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffffc4 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-240)}

theorem op97ffffc4_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-240)) s = op97ffffc4 s := by
  evaluateScalar op97ffffc4
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op1400000f (s : State) : State :=
  {s with pc := s.pc+60}

theorem op1400000f_eq (pr : Program) (s : State) :
    pr.evalInst (.b 60) s = op1400000f s := by
  evaluateScalar op1400000f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd28000c0 (s : State) : State :=
  {s with regs := s.regs.write 0 (6), pc := s.pc+4}

theorem opd28000c0_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 6 0) s = opd28000c0 s := by
  evaluateScalar opd28000c0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9101c3e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp + 112), pc := s.pc+4}

theorem op9101c3e1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 112 false) s = op9101c3e1 s := by
  evaluateScalar op9101c3e1
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd2800509 (s : State) : State :=
  {s with regs := s.regs.write 9 (40), pc := s.pc+4}

theorem opd2800509_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 40 0) s = opd2800509 s := by
  evaluateScalar opd2800509
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa9002420 (s : State) : State :=
  {s with mem := (s.mem.write64 (reg s 1) (reg s 0)).write64 (reg s 1+8) (reg s 9),pc := s.pc+4}

theorem opa9002420_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 1) 8 = true)
    (h1 : s.mem.canWrite (reg s 1+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 0) (.gpr 9) (.Offset (.gpr 1) 0)) s = opa9002420 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opa9002420
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa1503e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 21), pc := s.pc+4}

theorem opaa1503e0_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 21) .LSL 0) s = opaa1503e0 s := by
  evaluateScalar opaa1503e0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910203e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp + 128), pc := s.pc+4}

theorem op910203e2_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) s = op910203e2 s := by
  evaluateScalar op910203e2
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffd2f0 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-46144)}

theorem op97ffd2f0_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-46144)) s = op97ffd2f0 s := by
  evaluateScalar op97ffd2f0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opb50000e0 (s : State) : State :=
  if ((reg s 0 == 0#64) != true) then {s with pc := s.pc+28} else {s with pc := s.pc+4}

theorem opb50000e0_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 true (.gpr 0) 28) s = opb50000e0 s := by
  evaluateScalar opb50000e0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf94043e9 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (s.sp+128)), pc := s.pc+4}

theorem opf94043e9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+128) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 128)) s = opf94043e9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf94043e9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b0902a9 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 21 + reg s 9), pc := s.pc+4}

theorem op8b0902a9_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 9) (.gpr 21) (.gpr 9) .LSL 0) s = op8b0902a9 s := by
  evaluateScalar op8b0902a9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9400aea (s : State) : State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 23+16)), pc := s.pc+4}

theorem opf9400aea_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 23+16) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 23) 16)) s = opf9400aea s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400aea
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9000d2a (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 9+24) (reg s 10), pc := s.pc+4}

theorem opf9000d2a_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 9+24) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 10) (.Offset (.gpr 9) 24)) s = opf9000d2a s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9000d2a
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf900112a (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 9+32) (reg s 10), pc := s.pc+4}

theorem opf900112a_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 9+32) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 10) (.Offset (.gpr 9) 32)) s = opf900112a s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf900112a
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

def opa8c97bfd (s : State) : State :=
  {s with sp := s.sp+144, regs := (s.regs.write 29 (s.mem.read64 (s.sp))).write 30 (s.mem.read64 (s.sp+8)), pc := s.pc+4}

theorem opa8c97bfd_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp) 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 144)) s = opa8c97bfd s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar opa8c97bfd
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd65f03c0 (s : State) : State :=
  {s with pc := reg s 30}

theorem opd65f03c0_eq (pr : Program) (s : State) :
    pr.evalInst (.ret (.gpr 30)) s = opd65f03c0 s := by
  evaluateScalar opd65f03c0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

end Quic.OnOpenStream.ARM64
