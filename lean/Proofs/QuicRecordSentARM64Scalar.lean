import Proofs.QuicRecordSentARM64Decode

namespace Quic.RecordSent.ARM64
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

def opaa0103f4 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 1), pc := s.pc+4}

theorem opaa0103f4_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0) s = opaa0103f4 s := by
  evaluateScalar opaa0103f4
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9400289 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+0)), pc := s.pc+4}

theorem opf9400289_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+0) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) s = opf9400289 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400289
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b090275 (s : State) : State :=
  {s with regs := s.regs.write 21 (reg s 19 + reg s 9), pc := s.pc+4}

theorem op8b090275_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 21) (.gpr 19) (.gpr 9) .LSL 0) s = op8b090275 s := by
  evaluateScalar op8b090275
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa1503e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 21), pc := s.pc+4}

theorem opaa1503e0_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 21) .LSL 0) s = opaa1503e0 s := by
  evaluateScalar opaa1503e0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9122a2a1 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 21 + 2216), pc := s.pc+4}

theorem op9122a2a1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 21) 2216 false) s = op9122a2a1 s := by
  evaluateScalar op9122a2a1
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910103e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp + 64), pc := s.pc+4}

theorem op910103e2_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 64 false) s = op910103e2 s := by
  evaluateScalar op910103e2
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffffe8 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-96)}

theorem op97ffffe8_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-96)) s = op97ffffe8 s := by
  evaluateScalar op97ffffe8
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf94023e9 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (s.sp+64)), pc := s.pc+4}

theorem opf94023e9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+64) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 64)) s = opf94023e9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf94023e9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b09026a (s : State) : State :=
  {s with regs := s.regs.write 10 (reg s 19 + reg s 9), pc := s.pc+4}

theorem op8b09026a_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 10) (.gpr 19) (.gpr 9) .LSL 0) s = op8b09026a s := by
  evaluateScalar op8b09026a
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf94456a9 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 21+2216)), pc := s.pc+4}

theorem opf94456a9_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 21+2216) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 21) 2216)) s = opf94456a9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf94456a9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op91000529 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 9 + 1), pc := s.pc+4}

theorem op91000529_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false) s = op91000529 s := by
  evaluateScalar op91000529
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf90456a9 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 21+2216) (reg s 9), pc := s.pc+4}

theorem opf90456a9_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 21+2216) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 21) 2216)) s = opf90456a9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf90456a9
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

def opf9000149 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 10+0) (reg s 9), pc := s.pc+4}

theorem opf9000149_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 10+0) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 10) 0)) s = opf9000149 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9000149
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9406a69 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+208)), pc := s.pc+4}

theorem opf9406a69_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+208) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 208)) s = opf9406a69 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9406a69
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9000549 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 10+8) (reg s 9), pc := s.pc+4}

theorem opf9000549_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 10+8) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 10) 8)) s = opf9000549 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9000549
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9400e96 (s : State) : State :=
  {s with regs := s.regs.write 22 (s.mem.read64 (reg s 20+24)), pc := s.pc+4}

theorem opf9400e96_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+24) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 22) (.Offset (.gpr 20) 24)) s = opf9400e96 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400e96
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf940128b (s : State) : State :=
  {s with regs := s.regs.write 11 (s.mem.read64 (reg s 20+32)), pc := s.pc+4}

theorem opf940128b_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+32) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 20) 32)) s = opf940128b s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf940128b
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9400a8c (s : State) : State :=
  {s with regs := s.regs.write 12 (s.mem.read64 (reg s 20+16)), pc := s.pc+4}

theorem opf9400a8c_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+16) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 20) 16)) s = opf9400a8c s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400a8c
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf940168d (s : State) : State :=
  {s with regs := s.regs.write 13 (s.mem.read64 (reg s 20+40)), pc := s.pc+4}

theorem opf940168d_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+40) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 13) (.Offset (.gpr 20) 40)) s = opf940168d s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf940168d
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910006c9 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 22 + 1), pc := s.pc+4}

theorem op910006c9_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 9) (.gpr 22) 1 false) s = op910006c9 s := by
  evaluateScalar op910006c9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b0b2129 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 9 + (reg s 11 <<< 8)), pc := s.pc+4}

theorem op8b0b2129_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 9) (.gpr 9) (.gpr 11) .LSL 8) s = op8b0b2129 s := by
  evaluateScalar op8b0b2129
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b092189 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 12 + (reg s 9 <<< 8)), pc := s.pc+4}

theorem op8b092189_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 9) (.gpr 12) (.gpr 9) .LSL 8) s = op8b092189 s := by
  evaluateScalar op8b092189
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b0941a9 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 13 + (reg s 9 <<< 16)), pc := s.pc+4}

theorem op8b0941a9_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 9) (.gpr 13) (.gpr 9) .LSL 16) s = op8b0941a9 s := by
  evaluateScalar op8b0941a9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9000949 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 10+16) (reg s 9), pc := s.pc+4}

theorem opf9000949_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 10+16) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 10) 16)) s = opf9000949 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9000949
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op91006140 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 10 + 24), pc := s.pc+4}

theorem op91006140_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) (.gpr 10) 24 false) s = op91006140 s := by
  evaluateScalar op91006140
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9100c281 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 20 + 48), pc := s.pc+4}

theorem op9100c281_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 20) 48 false) s = op9100c281 s := by
  evaluateScalar op9100c281
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd37ced69 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 11 <<< 4), pc := s.pc+4}

theorem opd37ced69_eq (pr : Program) (s : State) :
    pr.evalInst (.bitfield .W64 .UBFM (.gpr 9) (.gpr 11) 60 59) s = opd37ced69 s := by
  evaluateScalar opd37ced69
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

def op910123e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp + 72), pc := s.pc+4}

theorem op910123e2_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 72 false) s = op910123e2 s := by
  evaluateScalar op910123e2
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffd744 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-41712)}

theorem op97ffd744_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-41712)) s = op97ffd744 s := by
  evaluateScalar op97ffd744
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf27e02df (s : State) : State :=
  {s with pstate := {n := (reg s 22 &&& 4#64).msb, z := ((reg s 22 &&& 4#64) == 0), c := false, v := false}, pc := s.pc+4}

theorem opf27e02df_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 22) 4) s = opf27e02df s := by
  evaluateScalar opf27e02df
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op540000a0 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem op540000a0_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 20) s = op540000a0 s := by
  evaluateScalar op540000a0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9445aa9 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 21+2224)), pc := s.pc+4}

theorem opf9445aa9_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 21+2224) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 21) 2224)) s = opf9445aa9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9445aa9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf940168a (s : State) : State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 20+40)), pc := s.pc+4}

theorem opf940168a_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+40) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 40)) s = opf940168a s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf940168a
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b0a0129 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 9 + reg s 10), pc := s.pc+4}

theorem op8b0a0129_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) s = op8b0a0129 s := by
  evaluateScalar op8b0a0129
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9045aa9 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 21+2224) (reg s 9), pc := s.pc+4}

theorem opf9045aa9_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 21+2224) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 21) 2224)) s = opf9045aa9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9045aa9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf27f02df (s : State) : State :=
  {s with pstate := {n := (reg s 22 &&& 2#64).msb, z := ((reg s 22 &&& 2#64) == 0), c := false, v := false}, pc := s.pc+4}

theorem opf27f02df_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 22) 2) s = opf27f02df s := by
  evaluateScalar opf27f02df
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op540001c0 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+56} else {s with pc := s.pc+4}

theorem op540001c0_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 56) s = op540001c0 s := by
  evaluateScalar op540001c0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op91004280 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 20 + 16), pc := s.pc+4}

theorem op91004280_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) (.gpr 20) 16 false) s = op91004280 s := by
  evaluateScalar op91004280
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910103e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp + 64), pc := s.pc+4}

theorem op910103e1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 64 false) s = op910103e1 s := by
  evaluateScalar op910103e1
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97fffdb9 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-2332)}

theorem op97fffdb9_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-2332)) s = op97fffdb9 s := by
  evaluateScalar op97fffdb9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b0902aa (s : State) : State :=
  {s with regs := s.regs.write 10 (reg s 21 + reg s 9), pc := s.pc+4}

theorem op8b0902aa_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 10) (.gpr 21) (.gpr 9) .LSL 0) s = op8b0902aa s := by
  evaluateScalar op8b0902aa
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf940f549 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 10+488)), pc := s.pc+4}

theorem opf940f549_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 10+488) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 10) 488)) s = opf940f549 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf940f549
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf900f549 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 10+488) (reg s 9), pc := s.pc+4}

theorem opf900f549_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 10+488) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 10) 488)) s = opf900f549 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf900f549
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9002149 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 10+64) (reg s 9), pc := s.pc+4}

theorem opf9002149_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 10+64) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 10) 64)) s = opf9002149 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9002149
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op91034261 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 19 + 208), pc := s.pc+4}

theorem op91034261_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 19) 208 false) s = op91034261 s := by
  evaluateScalar op91034261
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op94000337 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+3292}

theorem op94000337_eq (pr : Program) (s : State) :
    pr.evalInst (.bl 3292) s = op94000337 s := by
  evaluateScalar op94000337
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

end Quic.RecordSent.ARM64
