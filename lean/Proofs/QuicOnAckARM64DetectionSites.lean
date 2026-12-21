import Proofs.QuicOnAckARM64SaveFrame

namespace Quic.OnAck.ARM64

open Arm64
open Quic.Baseline Quic.OnAck.Registered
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

def inst620 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 19-reg s 27),pc := s.pc+4}

theorem at_inst620 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 620) :
    Path engine os.profile a.b [observe a.b.entry 155 s] s (inst620 s) := by
  apply wrapperAt e.geometry (size os _) ⟨155,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨155,by decide⟩ = .addSubShift .W64 .SUB (.gpr 9) (.gpr 19) (.gpr 27) .LSL 0 from rfl]
  evaluateScalar inst620
  have diff (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
    rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64),BitVec.add_comm (~~~y) x,BitVec.add_assoc]
  rw [diff]
  all_goals try rfl

def inst624 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp+8) (reg s 9)).write64 (s.sp+8+8) (reg s 20),pc := s.pc+4}

theorem at_inst624 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 624)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+8) 8 = true) (hi : s.mem.canWrite (s.sp+8+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 156 s] s (inst624 s) := by
  apply wrapperAt e.geometry (size os _) ⟨156,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨156,by decide⟩ = .stp .W64 (.gpr 9) (.gpr 20) (.Offset .sp 8) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo hi
  evaluateScalar inst624
  all_goals try rfl

def inst628 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 27),pc := s.pc+4}

theorem at_inst628 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 628) :
    Path engine os.profile a.b [observe a.b.entry 157 s] s (inst628 s) := by
  apply wrapperAt e.geometry (size os _) ⟨157,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨157,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 27) .LSL 0 from rfl]
  evaluateScalar inst628
  all_goals try rfl

def inst632 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+8),pc := s.pc+4}

theorem at_inst632 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 632) :
    Path engine os.profile a.b [observe a.b.entry 158 s] s (inst632 s) := by
  apply wrapperAt e.geometry (size os _) ⟨158,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨158,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 8 false from rfl]
  evaluateScalar inst632
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst640 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 24 0,pc := s.pc+4}

theorem at_inst640 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 640) :
    Path engine os.profile a.b [observe a.b.entry 160 s] s (inst640 s) := by
  apply wrapperAt e.geometry (size os _) ⟨160,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨160,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 24) 0 0 from rfl]
  evaluateScalar inst640
  all_goals try rfl

def inst644 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+2216)),pc := s.pc+4}

theorem at_inst644 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 644)
    (access : s.mem.canRead (reg s 19+2216) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 161 s] s (inst644 s) := by
  apply wrapperAt e.geometry (size os _) ⟨161,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨161,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 2216) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst644
  all_goals try rfl

def inst648 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 24) (~~~(reg s 9)) true).2,pc := s.pc+4}

theorem at_inst648 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 648) :
    Path engine os.profile a.b [observe a.b.entry 162 s] s (inst648 s) := by
  apply wrapperAt e.geometry (size os _) ⟨162,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨162,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 24) (.gpr 9) .LSL 0 from rfl]
  evaluateScalar inst648
  all_goals try rfl

def inst652 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+96} else {s with pc := s.pc+4}

theorem at_inst652 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 652) :
    Path engine os.profile a.b [observe a.b.entry 163 s] s (inst652 s) := by
  apply wrapperAt e.geometry (size os _) ⟨163,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨163,by decide⟩ = .bCond .CS 96 from rfl]
  evaluateScalar inst652
  all_goals try rfl

def inst656 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 24),pc := s.pc+4}

theorem at_inst656 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 656) :
    Path engine os.profile a.b [observe a.b.entry 164 s] s (inst656 s) := by
  apply wrapperAt e.geometry (size os _) ⟨164,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨164,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 24) .LSL 0 from rfl]
  evaluateScalar inst656
  all_goals try rfl

def inst660 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+144) (reg s 0),pc := s.pc+4}

theorem at_inst660 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 660)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+144) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 165 s] s (inst660 s) := by
  apply wrapperAt e.geometry (size os _) ⟨165,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨165,by decide⟩ = .str .X64 (.gpr 0) (.Offset .sp 144) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst660
  all_goals try rfl

def inst664 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 19),pc := s.pc+4}

theorem at_inst664 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 664) :
    Path engine os.profile a.b [observe a.b.entry 166 s] s (inst664 s) := by
  apply wrapperAt e.geometry (size os _) ⟨166,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨166,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0 from rfl]
  evaluateScalar inst664
  all_goals try rfl

def inst668 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+144),pc := s.pc+4}

theorem at_inst668 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 668) :
    Path engine os.profile a.b [observe a.b.entry 167 s] s (inst668 s) := by
  apply wrapperAt e.geometry (size os _) ⟨167,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨167,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 144 false from rfl]
  evaluateScalar inst668
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst672 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+152),pc := s.pc+4}

theorem at_inst672 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 672) :
    Path engine os.profile a.b [observe a.b.entry 168 s] s (inst672 s) := by
  apply wrapperAt e.geometry (size os _) ⟨168,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨168,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 152 false from rfl]
  evaluateScalar inst672
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst680 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+152)),pc := s.pc+4}

theorem at_inst680 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 680)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+152) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 170 s] s (inst680 s) := by
  apply wrapperAt e.geometry (size os _) ⟨170,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨170,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 152) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst680
  all_goals try rfl

end Quic.OnAck.ARM64
