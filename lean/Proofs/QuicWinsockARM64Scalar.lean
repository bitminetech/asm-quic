import Proofs.QuicWinsockARM64Fetch

namespace Quic.Winsock.ARM64
open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

variable {l : Load .windowsArm} {k : Service} {p : Key} {s t u : State} {es : List Event}


set_option linter.unusedSimpArgs false

def startup0 (s : State) : State :=
  {s with sp := s.sp-16, mem := (s.mem.write64 (s.sp-16) (reg s 29)).write64 (s.sp-16+8) (reg s 30), pc := s.pc+4}

theorem startup0_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp-16) 8 = true)
    (h2 : s.mem.canWrite (s.sp-16+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-16))) s = startup0 s := by
  simp [BitVec.sub_eq_add_neg] at h1 h2
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, startup0, h0, h1, h2]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def startup1 (s : State) : State :=
  {s with regs := s.regs.write 29 (s.sp), pc := s.pc+4}

theorem startup1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) s = startup1 s := by
  first | rfl | simp [startup1, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def startup2 (s : State) : State :=
  {s with sp := s.sp-416, pc := s.pc+4}

theorem startup2_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB .sp .sp 416 false) s = startup2 s := by
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, startup2]
  rw [← BitVec.add_assoc,BitVec.add_comm];rfl

def startup3 (s : State) : State :=
  {s with regs := s.regs.write 0 (514), pc := s.pc+4}

theorem startup3_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W32 .MOVZ (.gpr 0) 514 0) s = startup3 s := by
  first | rfl | simp [startup3, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def startup4 (s : State) : State :=
  {s with regs := s.regs.write 1 (s.sp), pc := s.pc+4}

theorem startup4_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 0 false) s = startup4 s := by
  first | rfl | simp [startup4, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def startup5 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+0x10ac}

theorem startup5_eq (pr : Program) (s : State) :
    pr.evalInst (.bl 0x10ac) s = startup5 s := by
  first | rfl | simp [startup5, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def startup6 (s : State) : State :=
  {s with regs := s.regs.write 16 ((s.pc &&& 0xfffffffffffff000#64)+4096), pc := s.pc+4}

theorem startup6_eq (pr : Program) (s : State) :
    pr.evalInst (.adr true (.gpr 16) 4096) s = startup6 s := by
  first | rfl | simp [startup6, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def startup7 (s : State) : State :=
  {s with regs := s.regs.write 16 (s.mem.read64 (reg s 16+0xc08)), pc := s.pc+4}

theorem startup7_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 16+0xc08) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 0xc08)) s = startup7 s := by
  try simp [reg, BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, startup7, h0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def startup8 (s : State) : State :=
  {s with pc := reg s 16}

theorem startup8_eq (pr : Program) (s : State) :
    pr.evalInst (.br (.gpr 16)) s = startup8 s := by
  first | rfl | simp [startup8, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def startup9 (s : State) : State :=
  {s with regs := s.regs.write 0 (((reg s 0).setWidth 32).setWidth 64), pc := s.pc+4}

theorem startup9_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W32 .ORR (.gpr 0) .xzr (.gpr 0) .LSL 0) s = startup9 s := by
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, startup9]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def startup10 (s : State) : State :=
  {s with sp := s.sp+416, pc := s.pc+4}

theorem startup10_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .sp .sp 416 false) s = startup10 s := by
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, startup10]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def startup11 (s : State) : State :=
  {s with sp := s.sp+16, regs := (s.regs.write 29 (s.mem.read64 s.sp)).write 30 (s.mem.read64 (s.sp+8)), pc := s.pc+4}

theorem startup11_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead s.sp 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 16)) s = startup11 s := by
  simp [BitVec.sub_eq_add_neg] at h1 h2
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, startup11, h0, h1, h2]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def startup12 (s : State) : State :=
  {s with pc := reg s 30}

theorem startup12_eq (pr : Program) (s : State) :
    pr.evalInst (.ret (.gpr 30)) s = startup12 s := by
  first | rfl | simp [startup12, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def reset0 (s : State) : State :=
  {s with sp := s.sp-16, mem := (s.mem.write64 (s.sp-16) (reg s 29)).write64 (s.sp-16+8) (reg s 30), pc := s.pc+4}

theorem reset0_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp-16) 8 = true)
    (h2 : s.mem.canWrite (s.sp-16+8) 8 = true) :
    pr.evalInst (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-16))) s = reset0 s := by
  simp [BitVec.sub_eq_add_neg] at h1 h2
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, reset0, h0, h1, h2]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def reset1 (s : State) : State :=
  {s with regs := s.regs.write 29 (s.sp), pc := s.pc+4}

theorem reset1_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) s = reset1 s := by
  first | rfl | simp [reset1, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def reset2 (s : State) : State :=
  {s with sp := s.sp-32, pc := s.pc+4}

theorem reset2_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .SUB .sp .sp 32 false) s = reset2 s := by
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, reset2]
  rw [← BitVec.add_assoc,BitVec.add_comm];rfl

def reset3 (s : State) : State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (reg s 0)), pc := s.pc+4}

theorem reset3_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 0) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 0) 0)) s = reset3 s := by
  try simp [reg, BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, reset3, h0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def reset4 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp+8) (reg s 1), pc := s.pc+4}

theorem reset4_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+8) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 1) (.Offset .sp 8)) s = reset4 s := by
  try simp [reg, BitVec.sub_eq_add_neg] at h0 h1
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, reset4, h0, h1]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def reset5 (s : State) : State :=
  {s with mem := s.mem.write64 (s.sp) (0), pc := s.pc+4}

theorem reset5_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite s.sp 8 = true) :
    pr.evalInst (.str .X64 .xzr (.Offset .sp 0)) s = reset5 s := by
  try simp [reg, BitVec.sub_eq_add_neg] at h0 h1
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, reset5, h0, h1]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def reset6 (s : State) : State :=
  {s with mem := s.mem.write32 (s.sp+16) (0), pc := s.pc+4}

theorem reset6_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+16) 4 = true) :
    pr.evalInst (.str .W32 .xzr (.Offset .sp 16)) s = reset6 s := by
  try simp [reg, BitVec.sub_eq_add_neg] at h0 h1
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, reset6, h0, h1]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def reset7 (s : State) : State :=
  {s with regs := s.regs.write 1 (12), pc := s.pc+4}

theorem reset7_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W32 .MOVZ (.gpr 1) 12 0) s = reset7 s := by
  first | rfl | simp [reset7, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def reset8 (s : State) : State :=
  {s with regs := s.regs.write 1 ((((reg s 1).setWidth 32).setWidth 64 &&& 65535) ||| 0x98000000), pc := s.pc+4}

theorem reset8_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W32 .MOVK (.gpr 1) 0x9800 16) s = reset8 s := by
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, reset8]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def reset9 (s : State) : State :=
  {s with regs := s.regs.write 2 (s.sp+16), pc := s.pc+4}

theorem reset9_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 16 false) s = reset9 s := by
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, reset9]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def reset10 (s : State) : State :=
  {s with regs := s.regs.write 3 (4), pc := s.pc+4}

theorem reset10_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W32 .MOVZ (.gpr 3) 4 0) s = reset10 s := by
  first | rfl | simp [reset10, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def reset11 (s : State) : State :=
  {s with regs := s.regs.write 4 (0), pc := s.pc+4}

theorem reset11_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 4) 0 0) s = reset11 s := by
  first | rfl | simp [reset11, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def reset12 (s : State) : State :=
  {s with regs := s.regs.write 5 (0), pc := s.pc+4}

theorem reset12_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W32 .MOVZ (.gpr 5) 0 0) s = reset12 s := by
  first | rfl | simp [reset12, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def reset13 (s : State) : State :=
  {s with regs := s.regs.write 6 (s.sp+20), pc := s.pc+4}

theorem reset13_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD (.gpr 6) .sp 20 false) s = reset13 s := by
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, reset13]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def reset14 (s : State) : State :=
  {s with regs := s.regs.write 7 (0), pc := s.pc+4}

theorem reset14_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 7) 0 0) s = reset14 s := by
  first | rfl | simp [reset14, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def reset15 (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+0x1060}

theorem reset15_eq (pr : Program) (s : State) :
    pr.evalInst (.bl 0x1060) s = reset15 s := by
  first | rfl | simp [reset15, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def reset16 (s : State) : State :=
  {s with regs := s.regs.write 16 ((s.pc &&& 0xfffffffffffff000#64)+4096), pc := s.pc+4}

theorem reset16_eq (pr : Program) (s : State) :
    pr.evalInst (.adr true (.gpr 16) 4096) s = reset16 s := by
  first | rfl | simp [reset16, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def reset17 (s : State) : State :=
  {s with regs := s.regs.write 16 (s.mem.read64 (reg s 16+0xbf8)), pc := s.pc+4}

theorem reset17_eq (pr : Program) (s : State)
    (h0 : s.mem.canRead (reg s 16+0xbf8) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 0xbf8)) s = reset17 s := by
  try simp [reg, BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, reset17, h0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def reset18 (s : State) : State :=
  {s with pc := reg s 16}

theorem reset18_eq (pr : Program) (s : State) :
    pr.evalInst (.br (.gpr 16)) s = reset18 s := by
  first | rfl | simp [reset18, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def reset19 (s : State) : State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (s.sp+8)), pc := s.pc+4}

theorem reset19_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+8) 8 = true) :
    pr.evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 8)) s = reset19 s := by
  try simp [reg, BitVec.sub_eq_add_neg] at h0 h1
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, reset19, h0, h1]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def reset20 (s : State) : State :=
  {s with regs := s.regs.write 0 (((reg s 0).setWidth 32).setWidth 64), pc := s.pc+4}

theorem reset20_eq (pr : Program) (s : State) :
    pr.evalInst (.logicalShift .W32 .ORR (.gpr 0) .xzr (.gpr 0) .LSL 0) s = reset20 s := by
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, reset20]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def reset21 (s : State) : State :=
  {s with mem := s.mem.write64 (reg s 9) (reg s 0), pc := s.pc+4}

theorem reset21_eq (pr : Program) (s : State)
    (h0 : s.mem.canWrite (reg s 9) 8 = true) :
    pr.evalInst (.str .X64 (.gpr 0) (.Offset (.gpr 9) 0)) s = reset21 s := by
  try simp [reg, BitVec.sub_eq_add_neg] at h0
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, reset21, h0]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def reset22 (s : State) : State :=
  {s with regs := s.regs.write 0 (0), pc := s.pc+4}

theorem reset22_eq (pr : Program) (s : State) :
    pr.evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) s = reset22 s := by
  first | rfl | simp [reset22, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

def reset23 (s : State) : State :=
  {s with sp := s.sp+32, pc := s.pc+4}

theorem reset23_eq (pr : Program) (s : State) :
    pr.evalInst (.addSubImm .W64 .ADD .sp .sp 32 false) s = reset23 s := by
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, reset23]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def reset24 (s : State) : State :=
  {s with sp := s.sp+16, regs := (s.regs.write 29 (s.mem.read64 s.sp)).write 30 (s.mem.read64 (s.sp+8)), pc := s.pc+4}

theorem reset24_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead s.sp 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 16)) s = reset24 s := by
  simp [BitVec.sub_eq_add_neg] at h1 h2
  simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide,
    execAddSubImm, evalAddSub, AddWithCarry64, evalLogical, shiftVal, shift32, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setMem, State.advancePC, State.setPC, reg, State.readReg32, BitVec.sub_eq_add_neg, BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, reset24, h0, h1, h2]
  all_goals try rfl
  all_goals try simp [BitVec.add_comm]

def reset25 (s : State) : State :=
  {s with pc := reg s 30}

theorem reset25_eq (pr : Program) (s : State) :
    pr.evalInst (.ret (.gpr 30)) s = reset25 s := by
  first | rfl | simp [reset25, Program.evalInst, execInstWithSvc, execMoveWide, execAddSubImm, evalAddSub,
    State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.advancePC, State.setPC, AddWithCarry64] <;> rfl

end Quic.Winsock.ARM64
