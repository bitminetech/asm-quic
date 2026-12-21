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

def inst584 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (0),pc := s.pc+4}

theorem at_inst584 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 584) :
    Path engine os.profile a.b [observe a.b.entry 146 s] s (inst584 s) := by
  apply wrapperAt e.geometry (size os _) ⟨146,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨146,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 1) 0 0 from rfl]
  evaluateScalar inst584
  all_goals try rfl

def inst588 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+16}

theorem at_inst588 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 588) :
    Path engine os.profile a.b [observe a.b.entry 147 s] s (inst588 s) := by
  apply wrapperAt e.geometry (size os _) ⟨147,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨147,by decide⟩ = .b 16 from rfl]
  evaluateScalar inst588
  all_goals try rfl

def inst592 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (7),pc := s.pc+4}

theorem at_inst592 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 592) :
    Path engine os.profile a.b [observe a.b.entry 148 s] s (inst592 s) := by
  apply wrapperAt e.geometry (size os _) ⟨148,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨148,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 1) 7 0 from rfl]
  evaluateScalar inst592
  all_goals try rfl

def inst596 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+8}

theorem at_inst596 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 596) :
    Path engine os.profile a.b [observe a.b.entry 149 s] s (inst596 s) := by
  apply wrapperAt e.geometry (size os _) ⟨149,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨149,by decide⟩ = .b 8 from rfl]
  evaluateScalar inst596
  all_goals try rfl

def inst600 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (10),pc := s.pc+4}

theorem at_inst600 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 600) :
    Path engine os.profile a.b [observe a.b.entry 150 s] s (inst600 s) := by
  apply wrapperAt e.geometry (size os _) ⟨150,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨150,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 1) 10 0 from rfl]
  evaluateScalar inst600
  all_goals try rfl

def inst604 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (s.sp+216)),pc := s.pc+4}

theorem at_inst604 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 604)
    (al : s.spAligned = true)
    (lo : s.mem.canRead (s.sp+216) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 151 s] s (inst604 s) := by
  apply wrapperAt e.geometry (size os _) ⟨151,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨151,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset .sp 216) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo
  evaluateScalar inst604
  all_goals try rfl

def inst608 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 20-reg s 10),pc := s.pc+4}

theorem at_inst608 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 608) :
    Path engine os.profile a.b [observe a.b.entry 152 s] s (inst608 s) := by
  apply wrapperAt e.geometry (size os _) ⟨152,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨152,by decide⟩ = .addSubShift .W64 .SUB (.gpr 9) (.gpr 20) (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst608
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def inst612 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+12}

theorem at_inst612 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 612) :
    Path engine os.profile a.b [observe a.b.entry 153 s] s (inst612 s) := by
  apply wrapperAt e.geometry (size os _) ⟨153,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨153,by decide⟩ = .b 12 from rfl]
  evaluateScalar inst612
  all_goals try rfl

def inst616 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (0),pc := s.pc+4}

theorem at_inst616 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 616) :
    Path engine os.profile a.b [observe a.b.entry 154 s] s (inst616 s) := by
  apply wrapperAt e.geometry (size os _) ⟨154,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨154,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 0 0 from rfl]
  evaluateScalar inst616
  all_goals try rfl

def inst620 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (7),pc := s.pc+4}

theorem at_inst620 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 620) :
    Path engine os.profile a.b [observe a.b.entry 155 s] s (inst620 s) := by
  apply wrapperAt e.geometry (size os _) ⟨155,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨155,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 1) 7 0 from rfl]
  evaluateScalar inst620
  all_goals try rfl

def inst624 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (s.sp+208)),pc := s.pc+4}

theorem at_inst624 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 624)
    (al : s.spAligned = true)
    (lo : s.mem.canRead (s.sp+208) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 156 s] s (inst624 s) := by
  apply wrapperAt e.geometry (size os _) ⟨156,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨156,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset .sp 208) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo
  evaluateScalar inst624
  all_goals try rfl

def inst628 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (reg s 10) (reg s 9)).write64 (reg s 10+0+8) (reg s 1),pc := s.pc+4}

theorem at_inst628 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 628)
    (lo : s.mem.canWrite (reg s 10) 8 = true) (hi : s.mem.canWrite (reg s 10+0+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 157 s] s (inst628 s) := by
  apply wrapperAt e.geometry (size os _) ⟨157,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨157,by decide⟩ = .stp .W64 (.gpr 9) (.gpr 1) (.Offset (.gpr 10) 0) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo hi
  evaluateScalar inst628
  all_goals try rfl

def inst632 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (0),pc := s.pc+4}

theorem at_inst632 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 632) :
    Path engine os.profile a.b [observe a.b.entry 158 s] s (inst632 s) := by
  apply wrapperAt e.geometry (size os _) ⟨158,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨158,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 0 0 from rfl]
  evaluateScalar inst632
  all_goals try rfl

end Quic.FrameAck.ARM64
