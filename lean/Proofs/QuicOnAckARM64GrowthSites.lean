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

def inst684 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 27+reg s 0),pc := s.pc+4}

theorem at_inst684 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 684) :
    Path engine os.profile a.b [observe a.b.entry 171 s] s (inst684 s) := by
  apply wrapperAt e.geometry (size os _) ⟨171,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨171,by decide⟩ = .addSubShift .W64 .ADD (.gpr 0) (.gpr 27) (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst684
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst688 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 24 (reg s 24+1),pc := s.pc+4}

theorem at_inst688 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 688) :
    Path engine os.profile a.b [observe a.b.entry 172 s] s (inst688 s) := by
  apply wrapperAt e.geometry (size os _) ⟨172,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨172,by decide⟩ = .addSubImm .W64 .ADD (.gpr 24) (.gpr 24) 1 false from rfl]
  evaluateScalar inst688
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst692 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 0+16)),pc := s.pc+4}

theorem at_inst692 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 692)
    (access : s.mem.canRead (reg s 0+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 173 s] s (inst692 s) := by
  apply wrapperAt e.geometry (size os _) ⟨173,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨173,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 16) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst692
  all_goals try rfl

def inst696 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 9 &&& 134217728).msb,z := (reg s 9 &&& 134217728) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst696 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 696) :
    Path engine os.profile a.b [observe a.b.entry 174 s] s (inst696 s) := by
  apply wrapperAt e.geometry (size os _) ⟨174,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨174,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 9) 134217728 from rfl]
  evaluateScalar inst696
  all_goals try rfl

def inst700 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+(-56)} else {s with pc := s.pc+4}

theorem at_inst700 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 700) :
    Path engine os.profile a.b [observe a.b.entry 175 s] s (inst700 s) := by
  apply wrapperAt e.geometry (size os _) ⟨175,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨175,by decide⟩ = .bCond .EQ (-56) from rfl]
  evaluateScalar inst700
  all_goals try rfl

def inst704 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (reg s 9 &&& 0xfffffffff7ffffff),pc := s.pc+4}

theorem at_inst704 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 704) :
    Path engine os.profile a.b [observe a.b.entry 176 s] s (inst704 s) := by
  apply wrapperAt e.geometry (size os _) ⟨176,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨176,by decide⟩ = .logicalImm .W64 .AND (.gpr 10) (.gpr 9) 0xfffffffff7ffffff from rfl]
  evaluateScalar inst704
  all_goals try rfl

def inst708 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 0+16) (reg s 10),pc := s.pc+4}

theorem at_inst708 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 708)
    (access : s.mem.canWrite (reg s 0+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 177 s] s (inst708 s) := by
  apply wrapperAt e.geometry (size os _) ⟨177,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨177,by decide⟩ = .str .X64 (.gpr 10) (.Offset (.gpr 0) 16) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst708
  all_goals try rfl

def inst712 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.mem.read64 (reg s 0+8)),pc := s.pc+4}

theorem at_inst712 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 712)
    (access : s.mem.canRead (reg s 0+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 178 s] s (inst712 s) := by
  apply wrapperAt e.geometry (size os _) ⟨178,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨178,by decide⟩ = .ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 0) 8) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst712
  all_goals try rfl

def inst716 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 9 &&& 0xffff),pc := s.pc+4}

theorem at_inst716 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 716) :
    Path engine os.profile a.b [observe a.b.entry 179 s] s (inst716 s) := by
  apply wrapperAt e.geometry (size os _) ⟨179,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨179,by decide⟩ = .logicalImm .W64 .AND (.gpr 2) (.gpr 9) 0xffff from rfl]
  evaluateScalar inst716
  all_goals try rfl

def inst720 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp+8) (reg s 1)).write64 (s.sp+8+8) (reg s 2),pc := s.pc+4}

theorem at_inst720 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 720)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+8) 8 = true) (hi : s.mem.canWrite (s.sp+8+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 180 s] s (inst720 s) := by
  apply wrapperAt e.geometry (size os _) ⟨180,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨180,by decide⟩ = .stp .W64 (.gpr 1) (.gpr 2) (.Offset .sp 8) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo hi
  evaluateScalar inst720
  all_goals try rfl

def inst724 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 19+2232),pc := s.pc+4}

theorem at_inst724 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 724) :
    Path engine os.profile a.b [observe a.b.entry 181 s] s (inst724 s) := by
  apply wrapperAt e.geometry (size os _) ⟨181,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨181,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) (.gpr 19) 2232 false from rfl]
  evaluateScalar inst724
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst728 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+8),pc := s.pc+4}

theorem at_inst728 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 728) :
    Path engine os.profile a.b [observe a.b.entry 182 s] s (inst728 s) := by
  apply wrapperAt e.geometry (size os _) ⟨182,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨182,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 8 false from rfl]
  evaluateScalar inst728
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst732 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+16),pc := s.pc+4}

theorem at_inst732 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 732) :
    Path engine os.profile a.b [observe a.b.entry 183 s] s (inst732 s) := by
  apply wrapperAt e.geometry (size os _) ⟨183,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨183,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 16 false from rfl]
  evaluateScalar inst732
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst736 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 3 (s.sp+32),pc := s.pc+4}

theorem at_inst736 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 736) :
    Path engine os.profile a.b [observe a.b.entry 184 s] s (inst736 s) := by
  apply wrapperAt e.geometry (size os _) ⟨184,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨184,by decide⟩ = .addSubImm .W64 .ADD (.gpr 3) .sp 32 false from rfl]
  evaluateScalar inst736
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst744 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+(-100)}

theorem at_inst744 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 744) :
    Path engine os.profile a.b [observe a.b.entry 186 s] s (inst744 s) := by
  apply wrapperAt e.geometry (size os _) ⟨186,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨186,by decide⟩ = .b (-100) from rfl]
  evaluateScalar inst744
  all_goals try rfl

end Quic.OnAck.ARM64
