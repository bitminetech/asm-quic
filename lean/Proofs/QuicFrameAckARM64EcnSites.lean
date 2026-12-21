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

def inst500 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~3#64) true).2,pc := s.pc+4}

theorem at_inst500 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 500) :
    Path engine os.profile a.b [observe a.b.entry 125 s] s (inst500 s) := by
  apply wrapperAt e.geometry (size os _) ⟨125,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨125,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 9) 3 false from rfl]
  evaluateScalar inst500
  all_goals try rfl

def inst504 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+48} else {s with pc := s.pc+4}

theorem at_inst504 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 504) :
    Path engine os.profile a.b [observe a.b.entry 126 s] s (inst504 s) := by
  apply wrapperAt e.geometry (size os _) ⟨126,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨126,by decide⟩ = .bCond .NE 48 from rfl]
  evaluateScalar inst504
  all_goals try rfl

def inst508 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+216)),pc := s.pc+4}

theorem at_inst508 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 508)
    (al : s.spAligned = true)
    (lo : s.mem.canRead (s.sp+216) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 127 s] s (inst508 s) := by
  apply wrapperAt e.geometry (size os _) ⟨127,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨127,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 216) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo
  evaluateScalar inst508
  all_goals try rfl

def inst512 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 20-reg s 0),pc := s.pc+4}

theorem at_inst512 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 512) :
    Path engine os.profile a.b [observe a.b.entry 128 s] s (inst512 s) := by
  apply wrapperAt e.geometry (size os _) ⟨128,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨128,by decide⟩ = .addSubShift .W64 .SUB (.gpr 9) (.gpr 20) (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst512
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def inst516 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (reg s 21-reg s 0),pc := s.pc+4}

theorem at_inst516 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 516) :
    Path engine os.profile a.b [observe a.b.entry 129 s] s (inst516 s) := by
  apply wrapperAt e.geometry (size os _) ⟨129,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨129,by decide⟩ = .addSubShift .W64 .SUB (.gpr 10) (.gpr 21) (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst516
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def inst520 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp+96) (reg s 9)).write64 (s.sp+96+8) (reg s 10),pc := s.pc+4}

theorem at_inst520 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 520)
    (al : s.spAligned = true)
    (lo : s.mem.canWrite (s.sp+96) 8 = true) (hi : s.mem.canWrite (s.sp+96+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 130 s] s (inst520 s) := by
  apply wrapperAt e.geometry (size os _) ⟨130,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨130,by decide⟩ = .stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 96) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo hi
  evaluateScalar inst520
  all_goals try rfl

def inst524 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+96#64),pc := s.pc+4}

theorem at_inst524 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 524) :
    Path engine os.profile a.b [observe a.b.entry 131 s] s (inst524 s) := by
  apply wrapperAt e.geometry (size os _) ⟨131,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨131,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 96 false from rfl]
  evaluateScalar inst524
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def inst528 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+112#64),pc := s.pc+4}

theorem at_inst528 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 528) :
    Path engine os.profile a.b [observe a.b.entry 132 s] s (inst528 s) := by
  apply wrapperAt e.geometry (size os _) ⟨132,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨132,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 112 false from rfl]
  evaluateScalar inst528
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def inst536 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+4} else {s with pc := s.pc+80}

theorem at_inst536 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 536) :
    Path engine os.profile a.b [observe a.b.entry 134 s] s (inst536 s) := by
  apply wrapperAt e.geometry (size os _) ⟨134,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨134,by decide⟩ = .cbz .W64 true (.gpr 0) 80 from rfl]
  evaluateScalar inst536
  all_goals try rfl

def inst540 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 20 (s.mem.read64 (s.sp+216)),pc := s.pc+4}

theorem at_inst540 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 540)
    (al : s.spAligned = true)
    (lo : s.mem.canRead (s.sp+216) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 135 s] s (inst540 s) := by
  apply wrapperAt e.geometry (size os _) ⟨135,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨135,by decide⟩ = .ldr .W64 .X64 false (.gpr 20) (.Offset .sp 216) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo
  evaluateScalar inst540
  all_goals try rfl

def inst544 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (s.sp+136)),pc := s.pc+4}

theorem at_inst544 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 544)
    (al : s.spAligned = true)
    (lo : s.mem.canRead (s.sp+136) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 136 s] s (inst544 s) := by
  apply wrapperAt e.geometry (size os _) ⟨136,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨136,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset .sp 136) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo
  evaluateScalar inst544
  all_goals try rfl

def inst548 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 20 (reg s 20+reg s 9),pc := s.pc+4}

theorem at_inst548 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 548) :
    Path engine os.profile a.b [observe a.b.entry 137 s] s (inst548 s) := by
  apply wrapperAt e.geometry (size os _) ⟨137,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨137,by decide⟩ = .addSubShift .W64 .ADD (.gpr 20) (.gpr 20) (.gpr 9) .LSL 0 from rfl]
  evaluateScalar inst548
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

end Quic.FrameAck.ARM64
