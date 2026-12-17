import Proofs.QuicStreamFreeARM64Decode

namespace Quic.StreamFree.ARM64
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

def opf9400034 (s : State) : State :=
  {s with regs := s.regs.write 20 (s.mem.read64 (reg s 1+0)), pc := s.pc+4}

theorem opf9400034_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 1+0) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 1) 0)) s = opf9400034 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400034
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b140374 (s : State) : State :=
  {s with regs := s.regs.write 20 (reg s 27 + reg s 20), pc := s.pc+4}

theorem op8b140374_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 20) (.gpr 27) (.gpr 20) .LSL 0) s = op8b140374 s := by
  evaluateScalar op8b140374
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op91002281 (s : State) : State :=
  {s with regs := s.regs.write 1 (reg s 20 + 8), pc := s.pc+4}

theorem op91002281_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) (.gpr 20) 8 false) s = op91002281 s := by
  evaluateScalar op91002281
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op910e4360 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 27 + 912), pc := s.pc+4}

theorem op910e4360_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 0) (.gpr 27) 912 false) s = op910e4360 s := by
  evaluateScalar op910e4360
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op9101a3e2 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp + 104), pc := s.pc+4}

theorem op9101a3e2_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 104 false) s = op9101a3e2 s := by
  evaluateScalar op9101a3e2
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffd43f (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-44804)}

theorem op97ffd43f_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-44804)) s = op97ffd43f s := by
  evaluateScalar op97ffd43f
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

def opaa0003f5 (s : State) : State :=
  {s with regs := s.regs.write 21 (reg s 0), pc := s.pc+4}

theorem opaa0003f5_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 0) .LSL 0) s = opaa0003f5 s := by
  evaluateScalar opaa0003f5
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9402680 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (reg s 20+72)), pc := s.pc+4}

theorem opf9402680_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+72) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 20) 72)) s = opf9402680 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9402680
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opb4000120 (s : State) : State :=
  if (reg s 0 == 0#64) then {s with pc := s.pc+36} else {s with pc := s.pc+4}

theorem opb4000120_eq (pr : Program) (s : State) :
    pr.evalInst (.cbz .W64 false (.gpr 0) 36) s = opb4000120 s := by
  evaluateScalar opb4000120
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op8b000369 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 27 + reg s 0), pc := s.pc+4}

theorem op8b000369_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .ADD (.gpr 9) (.gpr 27) (.gpr 0) .LSL 0) s = op8b000369 s := by
  evaluateScalar op8b000369
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9400129 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 9+0)), pc := s.pc+4}

theorem opf9400129_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 9+0) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 9) 0)) s = opf9400129 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400129
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9002689 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 20+72) (reg s 9), pc := s.pc+4}

theorem opf9002689_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 20+72) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 20) 72)) s = opf9002689 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9002689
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

def op97ffd2cb (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-46292)}

theorem op97ffd2cb_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-46292)) s = op97ffd2cb s := by
  evaluateScalar op97ffd2cb
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op17fffff7 (s : State) : State :=
  {s with pc := s.pc+(-36)}

theorem op17fffff7_eq (pr : Program) (s : State) :
    pr.evalInst (.b (-36)) s = op17fffff7 s := by
  evaluateScalar op17fffff7
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9409a80 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (reg s 20+304)), pc := s.pc+4}

theorem opf9409a80_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+304) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 20) 304)) s = opf9409a80 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9409a80
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9009a89 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 20+304) (reg s 9), pc := s.pc+4}

theorem opf9009a89_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 20+304) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 20) 304)) s = opf9009a89 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9009a89
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffd2c1 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-46332)}

theorem op97ffd2c1_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-46332)) s = op97ffd2c1 s := by
  evaluateScalar op97ffd2c1
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opcb1b0289 (s : State) : State :=
  {s with regs := s.regs.write 9 (reg s 20 - reg s 27), pc := s.pc+4}

theorem opcb1b0289_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUB (.gpr 9) (.gpr 20) (.gpr 27) .LSL 0) s = opcb1b0289 s := by
  evaluateScalar opcb1b0289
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

def op97ffd432 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-44856)}

theorem op97ffd432_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-44856)) s = op97ffd432 s := by
  evaluateScalar op97ffd432
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf94037f6 (s : State) : State :=
  {s with regs := s.regs.write 22 (s.mem.read64 (s.sp+104)), pc := s.pc+4}

theorem opf94037f6_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+104) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 22) (.Offset .sp 104)) s = opf94037f6 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf94037f6
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf94446a9 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 21+2184)), pc := s.pc+4}

theorem opf94446a9_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 21+2184) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 21) 2184)) s = opf94446a9 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf94446a9
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opeb16013f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~(reg s 22)) true).2, pc := s.pc+4}

theorem opeb16013f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 22) .LSL 0) s = opeb16013f s := by
  evaluateScalar opeb16013f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op54000081 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+16} else {s with pc := s.pc+4}

theorem op54000081_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE 16) s = op54000081 s := by
  evaluateScalar op54000081
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9400e8a (s : State) : State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 20+24)), pc := s.pc+4}

theorem opf9400e8a_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 20+24) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 24)) s = opf9400e8a s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400e8a
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf90446aa (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 21+2184) (reg s 10), pc := s.pc+4}

theorem opf90446aa_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 21+2184) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 10) (.Offset (.gpr 21) 2184)) s = opf90446aa s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf90446aa
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op14000010 (s : State) : State :=
  {s with pc := s.pc+64}

theorem op14000010_eq (pr : Program) (s : State) :
    pr.evalInst (.b 64) s = op14000010 s := by
  evaluateScalar op14000010
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opb100053f (s : State) : State :=
  {s with pstate := (AddWithCarry64 (reg s 9) 1 false).2,pc := s.pc+4}

theorem opb100053f_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADDS .xzr (.gpr 9) 1 false) s = opb100053f s := by
  evaluateScalar opb100053f
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op540001c0 (s : State) : State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+56} else {s with pc := s.pc+4}

theorem op540001c0_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .EQ 56) s = op540001c0 s := by
  evaluateScalar op540001c0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opaa0903e0 (s : State) : State :=
  {s with regs := s.regs.write 0 (reg s 9), pc := s.pc+4}

theorem opaa0903e0_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 9) .LSL 0) s = opaa0903e0 s := by
  evaluateScalar opaa0903e0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf90033e0 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+96) (reg s 0), pc := s.pc+4}

theorem opf90033e0_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+96) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 0) (.Offset .sp 96)) s = opf90033e0 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar opf90033e0
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op97ffd41b (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(-44948)}

theorem op97ffd41b_eq (pr : Program) (s : State) :
    pr.evalInst (.bl (-44948)) s = op97ffd41b s := by
  evaluateScalar op97ffd41b
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9400c09 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 0+24)), pc := s.pc+4}

theorem opf9400c09_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 0+24) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 24)) s = opf9400c09 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9400c09
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def op54fffe81 (s : State) : State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-48)} else {s with pc := s.pc+4}

theorem op54fffe81_eq (pr : Program) (s : State) :
    pr.evalInst (.bCond .NE (-48)) s = op54fffe81 s := by
  evaluateScalar op54fffe81
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opf9000c0a (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 0+24) (reg s 10), pc := s.pc+4}

theorem opf9000c0a_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 0+24) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 10) (.Offset (.gpr 0) 24)) s = opf9000c0a s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opf9000c0a
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def opb900069f (s : State) : State :=
  {s with mem := s.mem.write32 (reg s 20+4) (0), pc := s.pc+4}

theorem opb900069f_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 20+4) 4 = true) :
    pr.evalInst (.str .W32 .xzr (.Offset (.gpr 20) 4)) s = opb900069f s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0
  evaluateScalar opb900069f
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

end Quic.StreamFree.ARM64
