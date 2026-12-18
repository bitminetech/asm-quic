import Proofs.QuicOnStopSendingARM64Decode

namespace Quic.OnStopSending.ARM64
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

def opaa0003f3 (s : State) : State :=
  {s with regs := s.regs.write 19 (reg s 0), pc := s.pc+4}

theorem opaa0003f3_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) s = opaa0003f3 s := by
  evaluateScalar opaa0003f3
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa0203f4 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 2), pc := s.pc+4}

theorem opaa0203f4_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 2) .LSL 0) s = opaa0203f4 s := by
  evaluateScalar opaa0203f4
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9400835 (s : State) : State :=
  {s with regs := s.regs.write 21 (s.mem.read64 (reg s 1+16)), pc := s.pc+4}

theorem opf9400835_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 1+16) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 21) (.Offset (.gpr 1) 16)) s = opf9400835 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400835
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97fffeb0 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-1344)}

theorem op97fffeb0_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-1344)) s = op97fffeb0 s := by
  evaluateScalar op97fffeb0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9400689 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+8)), pc := s.pc+4}

theorem opf9400689_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+8) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 8)) s = opf9400689 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400689
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opb4000209 (s : State) : State :=
  if (reg s 9 == 0#64) then {s with pc := s.pc+64} else {s with pc := s.pc+4}

theorem opb4000209_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 9) 64) s = opb4000209 s := by
  evaluateScalar opb4000209
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b09026a (s : State) : State :=
  {s with regs := s.regs.write 10 (reg s 19 + reg s 9), pc := s.pc+4}

theorem op8b09026a_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 10) (.gpr 19) (.gpr 9) .LSL 0) s = op8b09026a s := by
  evaluateScalar op8b09026a
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9401949 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 10+48)), pc := s.pc+4}

theorem opf9401949_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 10+48) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 10) 48)) s = opf9401949 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9401949
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf275013f (s : State) : State :=
  {s with pstate := {n := (reg s 9 &&& 2048#64).msb, z := ((reg s 9 &&& 2048#64) == 0), c := false, v := false}, pc := s.pc+4}

theorem opf275013f_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 9) 2048) s = opf275013f s := by
  evaluateScalar opf275013f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op54000181 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+48} else {s with pc := s.pc+4}

theorem op54000181_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 48) s = op54000181 s := by
  evaluateScalar op54000181
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9001d55 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 10+56) (reg s 21), pc := s.pc+4}

theorem opf9001d55_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 10+56) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 21) (.Offset (.gpr 10) 56)) s = opf9001d55 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9001d55
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9002155 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 10+64) (reg s 21), pc := s.pc+4}

theorem opf9002155_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 10+64) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 21) (.Offset (.gpr 10) 64)) s = opf9002155 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9002155
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd281400b (s : State) : State :=
  {s with regs := s.regs.write 11 (2560), pc := s.pc+4}

theorem opd281400b_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 11) 2560 0) s = opd281400b s := by
  evaluateScalar opd281400b
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa0b0129 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 9 ||| reg s 11), pc := s.pc+4}

theorem opaa0b0129_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 9) (.gpr 9) (.gpr 11) .LSL 0) s = opaa0b0129 s := by
  evaluateScalar opaa0b0129
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf272013f (s : State) : State :=
  {s with pstate := {n := (reg s 9 &&& 16384#64).msb, z := ((reg s 9 &&& 16384#64) == 0), c := false, v := false}, pc := s.pc+4}

theorem opf272013f_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 9) 16384) s = opf272013f s := by
  evaluateScalar opf272013f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op54000041 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+8} else {s with pc := s.pc+4}

theorem op54000041_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 8) s = op54000041 s := by
  evaluateScalar op54000041
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opb27d0129 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 9 ||| 8#64), pc := s.pc+4}

theorem opb27d0129_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ORR (.gpr 9) (.gpr 9) 8) s = opb27d0129 s := by
  evaluateScalar opb27d0129
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9001949 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 10+48) (reg s 9), pc := s.pc+4}

theorem opf9001949_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 10+48) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 10) 48)) s = opf9001949 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9001949
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa1303e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 19), pc := s.pc+4}

theorem opaa1303e0_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0) s = opaa1303e0 s := by
  evaluateScalar opaa1303e0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op91002281 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 20 + 8), pc := s.pc+4}

theorem op91002281_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 20) 8 false) s = op91002281 s := by
  evaluateScalar op91002281
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97fffd4b (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-2772)}

theorem op97fffd4b_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-2772)) s = op97fffd4b s := by
  evaluateScalar op97fffd4b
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

end Quic.OnStopSending.ARM64
