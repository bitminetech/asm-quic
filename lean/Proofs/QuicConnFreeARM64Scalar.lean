import Proofs.QuicConnFreeARM64Decode

namespace Quic.ConnFree.ARM64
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

def opf9400033 (s : State) : State :=
  {s with regs := s.regs.write 19 (s.mem.read64 (reg s 1+0)), pc := s.pc+4}

theorem opf9400033_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 1+0) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 19) (.Offset (.gpr 1) 0)) s = opf9400033 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400033
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b130373 (s : State) : State :=
  {s with regs := s.regs.write 19 (reg s 27 + reg s 19), pc := s.pc+4}

theorem op8b130373_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 19) (.gpr 27) (.gpr 19) .LSL 0) s = op8b130373 s := by
  evaluateScalar op8b130373
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf943fa60 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (reg s 19+2032)), pc := s.pc+4}

theorem opf943fa60_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+2032) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 19) 2032)) s = opf943fa60 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf943fa60
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9003be0 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+112) (reg s 0), pc := s.pc+4}

theorem opf9003be0_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+112) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 0) (.Offset .sp 112)) s = opf9003be0 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf9003be0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9101c3e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp + 112), pc := s.pc+4}

theorem op9101c3e1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 112 false) s = op9101c3e1 s := by
  evaluateScalar op9101c3e1
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa1b03e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 27), pc := s.pc+4}

theorem opaa1b03e0_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 27) .LSL 0) s = opaa1b03e0 s := by
  evaluateScalar opaa1b03e0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffda2e (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-38728)}

theorem op97ffda2e_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-38728)) s = op97ffda2e s := by
  evaluateScalar op97ffda2e
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9444a76 (s : State) : State :=
  {s with regs := s.regs.write 22 (s.mem.read64 (reg s 19+2192)), pc := s.pc+4}

theorem opf9444a76_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+2192) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 22) (.Offset (.gpr 19) 2192)) s = opf9444a76 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9444a76
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opb40001f6 (s : State) : State :=
  if (reg s 22 == 0#64) then {s with pc := s.pc+60} else {s with pc := s.pc+4}

theorem opb40001f6_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 22) 60) s = opb40001f6 s := by
  evaluateScalar opb40001f6
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9444e69 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+2200)), pc := s.pc+4}

theorem opf9444e69_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+2200) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 2200)) s = opf9444e69 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9444e69
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b16036a (s : State) : State :=
  {s with regs := s.regs.write 10 (reg s 27 + reg s 22), pc := s.pc+4}

theorem op8b16036a_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 10) (.gpr 27) (.gpr 22) .LSL 0) s = op8b16036a s := by
  evaluateScalar op8b16036a
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b091d4a (s : State) : State :=
  {s with regs := s.regs.write 10 (reg s 10 + (reg s 9 <<< 7)), pc := s.pc+4}

theorem op8b091d4a_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 9) .LSL 7) s = op8b091d4a s := by
  evaluateScalar op8b091d4a
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9400140 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (reg s 10+0)), pc := s.pc+4}

theorem opf9400140_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 10+0) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 10) 0)) s = opf9400140 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400140
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opb40000a0 (s : State) : State :=
  if (reg s 0 == 0#64) then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem opb40000a0_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 0) 20) s = opb40000a0 s := by
  evaluateScalar opb40000a0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffda23 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-38772)}

theorem op97ffda23_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-38772)) s = op97ffda23 s := by
  evaluateScalar op97ffda23
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa1603e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 22), pc := s.pc+4}

theorem opaa1603e0_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) s = opaa1603e0 s := by
  evaluateScalar opaa1603e0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffda1e (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-38792)}

theorem op97ffda1e_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-38792)) s = op97ffda1e s := by
  evaluateScalar op97ffda1e
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf940a660 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (reg s 19+328)), pc := s.pc+4}

theorem opf940a660_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+328) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 19) 328)) s = opf940a660 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf940a660
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffda19 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-38812)}

theorem op97ffda19_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-38812)) s = op97ffda19 s := by
  evaluateScalar op97ffda19
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op91056274 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 19 + 344), pc := s.pc+4}

theorem op91056274_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 20) (.gpr 19) 344 false) s = op91056274 s := by
  evaluateScalar op91056274
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd2800075 (s : State) : State :=
  {s with regs := s.regs.write 21 (3), pc := s.pc+4}

theorem opd2800075_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 21) 3 0) s = opd2800075 s := by
  evaluateScalar opd2800075
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf940ba80 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (reg s 20+368)), pc := s.pc+4}

theorem opf940ba80_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+368) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 20) 368)) s = opf940ba80 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf940ba80
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffda12 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-38840)}

theorem op97ffda12_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-38840)) s = op97ffda12 s := by
  evaluateScalar op97ffda12
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf940c680 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (reg s 20+392)), pc := s.pc+4}

theorem opf940c680_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+392) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 20) 392)) s = opf940c680 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf940c680
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffda0d (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-38860)}

theorem op97ffda0d_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-38860)) s = op97ffda0d s := by
  evaluateScalar op97ffda0d
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf900ba9f (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 20+368) (0), pc := s.pc+4}

theorem opf900ba9f_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 20+368) 8 = true) :
    pr.evalInst (.str .X64 .xzr (.Offset (.gpr 20) 368)) s = opf900ba9f s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf900ba9f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf900c69f (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 20+392) (0), pc := s.pc+4}

theorem opf900c69f_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 20+392) 8 = true) :
    pr.evalInst (.str .X64 .xzr (.Offset (.gpr 20) 392)) s = opf900c69f s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf900c69f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9107c294 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 20 + 496), pc := s.pc+4}

theorem op9107c294_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 20) (.gpr 20) 496 false) s = op9107c294 s := by
  evaluateScalar op9107c294
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf10006b5 (s : State) : State :=
  {s with regs := s.regs.write 21 (AddWithCarry64 (reg s 21) (~~~1#64) true).1, pstate := (AddWithCarry64 (reg s 21) (~~~1#64) true).2, pc := s.pc+4}

theorem opf10006b5_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUBS (.gpr 21) (.gpr 21) 1 false) s = opf10006b5 s := by
  evaluateScalar opf10006b5
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op54fffe41 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-56)} else {s with pc := s.pc+4}

theorem op54fffe41_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE (-56)) s = op54fffe41 s := by
  evaluateScalar op54fffe41
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9444674 (s : State) : State :=
  {s with regs := s.regs.write 20 (s.mem.read64 (reg s 19+2184)), pc := s.pc+4}

theorem opf9444674_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 19+2184) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 19) 2184)) s = opf9444674 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9444674
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opb100069f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 20) 1 false).2,pc := s.pc+4}

theorem opb100069f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADDS .xzr (.gpr 20) 1 false) s = opb100069f s := by
  evaluateScalar opb100069f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op540001a0 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+52} else {s with pc := s.pc+4}

theorem op540001a0_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 52) s = op540001a0 s := by
  evaluateScalar op540001a0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf90033f4 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+96) (reg s 20), pc := s.pc+4}

theorem opf90033f4_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+96) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 20) (.Offset .sp 96)) s = opf90033f4 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf90033f4
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910e8360 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 27 + 928), pc := s.pc+4}

theorem op910e8360_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) (.gpr 27) 928 false) s = op910e8360 s := by
  evaluateScalar op910e8360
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

def op97ffdb70 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-37440)}

theorem op97ffdb70_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-37440)) s = op97ffdb70 s := by
  evaluateScalar op97ffdb70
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

def op8b000360 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 27 + reg s 0), pc := s.pc+4}

theorem op8b000360_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 0) (.gpr 27) (.gpr 0) .LSL 0) s = op8b000360 s := by
  evaluateScalar op8b000360
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9400c14 (s : State) : State :=
  {s with regs := s.regs.write 20 (s.mem.read64 (reg s 0+24)), pc := s.pc+4}

theorem opf9400c14_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 0+24) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 0) 24)) s = opf9400c14 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400c14
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9101a3e1 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp + 104), pc := s.pc+4}

theorem op9101a3e1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 104 false) s = op9101a3e1 s := by
  evaluateScalar op9101a3e1
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op94000716 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+7256}

theorem op94000716_eq (pr : Program) (s : State) :
    pr.evalInst (.bl 7256) s = op94000716 s := by
  evaluateScalar op94000716
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op17fffff3 (s : State) : State :=
  {s with pc := s.pc+(-52)}

theorem op17fffff3_eq (pr : Program) (s : State) :
    pr.evalInst (.b (-52)) s = op17fffff3 s := by
  evaluateScalar op17fffff3
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf903fa7f (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 19+2032) (0), pc := s.pc+4}

theorem opf903fa7f_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 19+2032) 8 = true) :
    pr.evalInst (.str .X64 .xzr (.Offset (.gpr 19) 2032)) s = opf903fa7f s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf903fa7f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9044a7f (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 19+2192) (0), pc := s.pc+4}

theorem opf9044a7f_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 19+2192) 8 = true) :
    pr.evalInst (.str .X64 .xzr (.Offset (.gpr 19) 2192)) s = opf9044a7f s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9044a7f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf900a67f (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 19+328) (0), pc := s.pc+4}

theorem opf900a67f_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 19+328) 8 = true) :
    pr.evalInst (.str .X64 .xzr (.Offset (.gpr 19) 328)) s = opf900a67f s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf900a67f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opb900067f (s : State) : State :=
  {s with mem := s.mem.write32 (reg s 19+4) (0), pc := s.pc+4}

theorem opb900067f_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 19+4) 4 = true) :
    pr.evalInst (.str .W32 .xzr (.Offset (.gpr 19) 4)) s = opb900067f s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opb900067f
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
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opd65f03c0 (s : State) : State :=
  {s with pc := reg s 30}

theorem opd65f03c0_eq (pr : Program) (s : State) :
    pr.evalInst (.ret (.gpr 30)) s = opd65f03c0 s := by
  evaluateScalar opd65f03c0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

end Quic.ConnFree.ARM64
