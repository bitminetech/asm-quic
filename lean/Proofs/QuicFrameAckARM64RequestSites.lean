import Proofs.QuicFrameAckARM64SaveFrame

namespace Quic.FrameAck.ARM64

open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execLogicalImm,execBitfield,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,Arm64.State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,extendVal,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,Arm64.State.readReg,Arm64.State.readReg64,Arm64.State.writeReg,
    Arm64.State.writeReg64,Arm64.State.setMem,Arm64.State.advancePC,Arm64.State.setPC,reg,Arm64.State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, *]))

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Arm64.State}

def inst28 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 27 (reg s 0),pc := s.pc+4}

theorem at_inst28 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 28) :
    Path engine os.profile a.b [observe a.b.entry 7 s] s (inst28 s) := by
  apply wrapperAt e.geometry (size os _) ⟨7,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨7,by decide⟩ = .logicalShift .W64 .ORR (.gpr 27) .xzr (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst28
  all_goals try rfl

def inst32 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 28 (reg s 3),pc := s.pc+4}

theorem at_inst32 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 32) :
    Path engine os.profile a.b [observe a.b.entry 8 s] s (inst32 s) := by
  apply wrapperAt e.geometry (size os _) ⟨8,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨8,by decide⟩ = .logicalShift .W64 .ORR (.gpr 28) .xzr (.gpr 3) .LSL 0 from rfl]
  evaluateScalar inst32
  all_goals try rfl

def inst36 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 9 (s.mem.read64 (reg s 1))).write 22 (s.mem.read64 (reg s 1+0+8)),pc := s.pc+4}

theorem at_inst36 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 36)
    (lo : s.mem.canRead (reg s 1) 8 = true) (hi : s.mem.canRead (reg s 1+0+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 9 s] s (inst36 s) := by
  apply wrapperAt e.geometry (size os _) ⟨9,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨9,by decide⟩ = .ldp .W64 false (.gpr 9) (.gpr 22) (.Offset (.gpr 1) 0) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo hi
  evaluateScalar inst36
  all_goals try rfl

def inst40 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 19 (reg s 27+reg s 9),pc := s.pc+4}

theorem at_inst40 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 40) :
    Path engine os.profile a.b [observe a.b.entry 10 s] s (inst40 s) := by
  apply wrapperAt e.geometry (size os _) ⟨10,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨10,by decide⟩ = .addSubShift .W64 .ADD (.gpr 19) (.gpr 27) (.gpr 9) .LSL 0 from rfl]
  evaluateScalar inst40
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def inst44 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 9 (s.mem.read64 (reg s 1+16))).write 10 (s.mem.read64 (reg s 1+16+8)),pc := s.pc+4}

theorem at_inst44 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 44)
    (lo : s.mem.canRead (reg s 1+16) 8 = true) (hi : s.mem.canRead (reg s 1+16+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 11 s] s (inst44 s) := by
  apply wrapperAt e.geometry (size os _) ⟨11,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨11,by decide⟩ = .ldp .W64 false (.gpr 9) (.gpr 10) (.Offset (.gpr 1) 16) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo hi
  evaluateScalar inst44
  all_goals try rfl

def inst48 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (reg s 28+96) (reg s 9)).write64 (reg s 28+96+8) (0),pc := s.pc+4}

theorem at_inst48 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 48)
    (lo : s.mem.canWrite (reg s 28+96) 8 = true) (hi : s.mem.canWrite (reg s 28+96+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 12 s] s (inst48 s) := by
  apply wrapperAt e.geometry (size os _) ⟨12,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨12,by decide⟩ = .stp .W64 (.gpr 9) .xzr (.Offset (.gpr 28) 96) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo hi
  evaluateScalar inst48
  all_goals try rfl

def inst52 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 11 (s.mem.read64 (reg s 1+32)),pc := s.pc+4}

theorem at_inst52 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 52)
    (lo : s.mem.canRead (reg s 1+32) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 13 s] s (inst52 s) := by
  apply wrapperAt e.geometry (size os _) ⟨13,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨13,by decide⟩ = .ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 1) 32) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo
  evaluateScalar inst52
  all_goals try rfl

def inst56 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 2+reg s 11),pc := s.pc+4}

theorem at_inst56 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 56) :
    Path engine os.profile a.b [observe a.b.entry 14 s] s (inst56 s) := by
  apply wrapperAt e.geometry (size os _) ⟨14,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨14,by decide⟩ = .addSubShift .W64 .ADD (.gpr 21) (.gpr 2) (.gpr 11) .LSL 0 from rfl]
  evaluateScalar inst56
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def inst60 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp+208) (reg s 4)).write64 (s.sp+208+8) (reg s 2),pc := s.pc+4}

theorem at_inst60 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 60)
    (al : s.spAligned = true)
    (lo : s.mem.canWrite (s.sp+208) 8 = true) (hi : s.mem.canWrite (s.sp+208+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 15 s] s (inst60 s) := by
  apply wrapperAt e.geometry (size os _) ⟨15,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨15,by decide⟩ = .stp .W64 (.gpr 4) (.gpr 2) (.Offset .sp 208) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo hi
  evaluateScalar inst60
  all_goals try rfl

def inst64 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 23 (reg s 28+128#64),pc := s.pc+4}

theorem at_inst64 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 64) :
    Path engine os.profile a.b [observe a.b.entry 16 s] s (inst64 s) := by
  apply wrapperAt e.geometry (size os _) ⟨16,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨16,by decide⟩ = .addSubImm .W64 .ADD (.gpr 23) (.gpr 28) 128 false from rfl]
  evaluateScalar inst64
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def inst68 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 2),pc := s.pc+4}

theorem at_inst68 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 68) :
    Path engine os.profile a.b [observe a.b.entry 17 s] s (inst68 s) := by
  apply wrapperAt e.geometry (size os _) ⟨17,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨17,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 2) .LSL 0 from rfl]
  evaluateScalar inst68
  all_goals try rfl

def inst72 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 1+24#64),pc := s.pc+4}

theorem at_inst72 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 72) :
    Path engine os.profile a.b [observe a.b.entry 18 s] s (inst72 s) := by
  apply wrapperAt e.geometry (size os _) ⟨18,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨18,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) (.gpr 1) 24 false from rfl]
  evaluateScalar inst72
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def inst76 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 28+64#64),pc := s.pc+4}

theorem at_inst76 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 76) :
    Path engine os.profile a.b [observe a.b.entry 19 s] s (inst76 s) := by
  apply wrapperAt e.geometry (size os _) ⟨19,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨19,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 28) 64 false from rfl]
  evaluateScalar inst76
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

end Quic.FrameAck.ARM64
