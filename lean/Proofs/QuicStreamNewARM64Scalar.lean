import Proofs.QuicStreamNewARM64Decode

namespace Quic.StreamNew.ARM64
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
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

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
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa0003fb (s : State) : State :=
  {s with regs := s.regs.write 27 (reg s 0), pc := s.pc+4}

theorem opaa0003fb_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 27) .xzr (.gpr 0) .LSL 0) s = opaa0003fb s := by
  evaluateScalar opaa0003fb
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa0103f5 (s : State) : State :=
  {s with regs := s.regs.write 21 (reg s 1), pc := s.pc+4}

theorem opaa0103f5_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 1) .LSL 0) s = opaa0103f5 s := by
  evaluateScalar opaa0103f5
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf941d369 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 27+928)), pc := s.pc+4}

theorem opf941d369_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 27+928) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 27) 928)) s = opf941d369 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf941d369
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b090376 (s : State) : State :=
  {s with regs := s.regs.write 22 (reg s 27 + reg s 9), pc := s.pc+4}

theorem op8b090376_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 22) (.gpr 27) (.gpr 9) .LSL 0) s = op8b090376 s := by
  evaluateScalar op8b090376
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa1603e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 22), pc := s.pc+4}

theorem opaa1603e0_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) s = opaa1603e0 s := by
  evaluateScalar opaa1603e0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910ea361 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 27 + 936), pc := s.pc+4}

theorem op910ea361_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 27) 936 false) s = op910ea361 s := by
  evaluateScalar op910ea361
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd2802c09 (s : State) : State :=
  {s with regs := s.regs.write 9 (352), pc := s.pc+4}

theorem opd2802c09_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 9) 352 0) s = opd2802c09 s := by
  evaluateScalar opd2802c09
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf90033e9 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+96) (reg s 9), pc := s.pc+4}

theorem opf90033e9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+96) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset .sp 96)) s = opf90033e9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf90033e9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910183e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp + 96), pc := s.pc+4}

theorem op910183e2_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 96 false) s = op910183e2 s := by
  evaluateScalar op910183e2
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9101a3e3 (s : State) : State :=
  {s with regs := s.regs.write 3 (s.sp + 104), pc := s.pc+4}

theorem op9101a3e3_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 3) .sp 104 false) s = op9101a3e3 s := by
  evaluateScalar op9101a3e3
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffd49b (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-44436)}

theorem op97ffd49b_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-44436)) s = op97ffd49b s := by
  evaluateScalar op97ffd49b
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opb5000500 (s : State) : State :=
  if ((reg s 0 == 0#64) != true) then {s with pc := s.pc+160} else {s with pc := s.pc+4}

theorem opb5000500_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 true (.gpr 0) 160) s = opb5000500 s := by
  evaluateScalar opb5000500
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf94002b3 (s : State) : State :=
  {s with regs := s.regs.write 19 (s.mem.read64 (reg s 21+0)), pc := s.pc+4}

theorem opf94002b3_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 21+0) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 19) (.Offset (.gpr 21) 0)) s = opf94002b3 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf94002b3
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b130373 (s : State) : State :=
  {s with regs := s.regs.write 19 (reg s 27 + reg s 19), pc := s.pc+4}

theorem op8b130373_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 19) (.gpr 27) (.gpr 19) .LSL 0) s = op8b130373 s := by
  evaluateScalar op8b130373
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf94037e9 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (s.sp+104)), pc := s.pc+4}

theorem opf94037e9_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+104) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 104)) s = opf94037e9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf94037e9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b0902d6 (s : State) : State :=
  {s with regs := s.regs.write 22 (reg s 22 + reg s 9), pc := s.pc+4}

theorem op8b0902d6_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 22) (.gpr 22) (.gpr 9) .LSL 0) s = op8b0902d6 s := by
  evaluateScalar op8b0902d6
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opcb1b0269 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 19 - reg s 27), pc := s.pc+4}

theorem opcb1b0269_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 9) (.gpr 19) (.gpr 27) .LSL 0) s = opcb1b0269 s := by
  evaluateScalar opcb1b0269
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910e4360 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 27 + 912), pc := s.pc+4}

theorem op910e4360_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) (.gpr 27) 912 false) s = op910e4360 s := by
  evaluateScalar op910e4360
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910183e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp + 96), pc := s.pc+4}

theorem op910183e1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) s = op910183e1 s := by
  evaluateScalar op910183e1
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9101a3e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp + 104), pc := s.pc+4}

theorem op9101a3e2_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 104 false) s = op9101a3e2 s := by
  evaluateScalar op9101a3e2
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffd468 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-44640)}

theorem op97ffd468_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-44640)) s = op97ffd468 s := by
  evaluateScalar op97ffd468
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf94037e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+104)), pc := s.pc+4}

theorem opf94037e0_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+104) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 104)) s = opf94037e0 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf94037e0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf90006c0 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 22+8) (reg s 0), pc := s.pc+4}

theorem opf90006c0_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 22+8) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 0) (.Offset (.gpr 22) 8)) s = opf90006c0 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf90006c0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opb9400269 (s : State) : State :=
  {s with regs := s.regs.write 9 ((s.mem.read32 (reg s 19)).setWidth 64), pc := s.pc+4}

theorem opb9400269_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19) 4 = true) :
    pr.evalInst (.ldr .W32 .W32 false (.gpr 9) (.Offset (.gpr 19) 0)) s = opb9400269 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opb9400269
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9000ac9 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 22+16) (reg s 9), pc := s.pc+4}

theorem opf9000ac9_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 22+16) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 22) 16)) s = opf9000ac9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9000ac9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa940aab4 (s : State) : State :=
  {s with regs := (s.regs.write 20 (s.mem.read64 (reg s 21+8))).write 10 (s.mem.read64 (reg s 21+8+8)), pc := s.pc+4}

theorem opa940aab4_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 21+8) 8 = true)
    (h1 : s.mem.canRead (reg s 21+8+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 20) (.gpr 10) (.Offset (.gpr 21) 8)) s = opa940aab4 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opa940aab4
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opa9022ad4 (s : State) : State :=
  {s with mem := (s.mem.write64 (reg s 22+32) (reg s 20)).write64 (reg s 22+32+8) (reg s 10),pc := s.pc+4}

theorem opa9022ad4_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 22+32) 8 = true)
    (h1 : s.mem.canWrite (reg s 22+32+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 20) (.gpr 10) (.Offset (.gpr 22) 32)) s = opa9022ad4 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opa9022ad4
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opb100069f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 20) 1 false).2,pc := s.pc+4}

theorem opb100069f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADDS .xzr (.gpr 20) 1 false) s = opb100069f s := by
  evaluateScalar opb100069f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9a9f17f5 (s : State) : State :=
  {s with regs := s.regs.write 21 (if ConditionHolds .NE s.pstate then 0 else 1), pc := s.pc+4}

theorem op9a9f17f5_eq (pr : Program) (s : State) :
    pr.evalInst (.condSelect .W64 .CSINC (.gpr 21) .xzr .xzr .NE) s = op9a9f17f5 s := by
  evaluateScalar op9a9f17f5
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opb27f02a9 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 21 ||| 2#64), pc := s.pc+4}

theorem opb27f02a9_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalImm .W64 .ORR (.gpr 9) (.gpr 21) 2) s = opb27f02a9 s := by
  evaluateScalar opb27f02a9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9001ac9 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 22+48) (reg s 9), pc := s.pc+4}

theorem opf9001ac9_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 22+48) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 22) 48)) s = opf9001ac9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9001ac9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op92800009 (s : State) : State :=
  {s with regs := s.regs.write 9 (-1), pc := s.pc+4}

theorem op92800009_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVN (.gpr 9) 0 0) s = op92800009 s := by
  evaluateScalar op92800009
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf900a6c9 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 22+328) (reg s 9), pc := s.pc+4}

theorem opf900a6c9_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 22+328) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 22) 328)) s = opf900a6c9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf900a6c9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9404369 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 27+128)), pc := s.pc+4}

theorem opf9404369_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 27+128) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 27) 128)) s = opf9404369 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9404369
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf900aac9 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 22+336) (reg s 9), pc := s.pc+4}

theorem opf900aac9_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 22+336) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 22) 336)) s = opf900aac9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf900aac9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9440a69 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+2064)), pc := s.pc+4}

theorem opf9440a69_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+2064) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 2064)) s = opf9440a69 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9440a69
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9440e6a (s : State) : State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 19+2072)), pc := s.pc+4}

theorem opf9440e6a_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+2072) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 19) 2072)) s = opf9440e6a s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9440e6a
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9a890149 (s : State) : State :=
  {s with regs := s.regs.write 9 (if ConditionHolds .EQ s.pstate then reg s 10 else reg s 9), pc := s.pc+4}

theorem op9a890149_eq (pr : Program) (s : State) :
    pr.evalInst (.condSelect .W64 .CSEL (.gpr 9) (.gpr 10) (.gpr 9) .EQ) s = op9a890149 s := by
  evaluateScalar op9a890149
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9003ec9 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 22+120) (reg s 9), pc := s.pc+4}

theorem opf9003ec9_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 22+120) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 22) 120)) s = opf9003ec9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9003ec9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9444669 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+2184)), pc := s.pc+4}

theorem opf9444669_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+2184) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 2184)) s = opf9444669 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9444669
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9000ec9 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 22+24) (reg s 9), pc := s.pc+4}

theorem opf9000ec9_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 22+24) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 22) 24)) s = opf9000ec9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9000ec9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opcb1b02c9 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 22 - reg s 27), pc := s.pc+4}

theorem opcb1b02c9_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 9) (.gpr 22) (.gpr 27) .LSL 0) s = opcb1b02c9 s := by
  evaluateScalar opcb1b02c9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910e8360 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 27 + 928), pc := s.pc+4}

theorem op910e8360_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) (.gpr 27) 928 false) s = op910e8360 s := by
  evaluateScalar op910e8360
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffd46a (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-44632)}

theorem op97ffd46a_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-44632)) s = op97ffd46a s := by
  evaluateScalar op97ffd46a
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9044660 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 19+2184) (reg s 0), pc := s.pc+4}

theorem opf9044660_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 19+2184) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 0) (.Offset (.gpr 19) 2184)) s = opf9044660 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9044660
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd2800000 (s : State) : State :=
  {s with regs := s.regs.write 0 (0), pc := s.pc+4}

theorem opd2800000_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) s = opd2800000 s := by
  evaluateScalar opd2800000
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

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
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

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
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd65f03c0 (s : State) : State :=
  {s with pc := reg s 30}

theorem opd65f03c0_eq (pr : Program) (s : State) :
    pr.evalInst (.ret (.gpr 30)) s = opd65f03c0 s := by
  evaluateScalar opd65f03c0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

end Quic.StreamNew.ARM64
