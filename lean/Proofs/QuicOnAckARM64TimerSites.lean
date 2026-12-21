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

def inst748 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 19+2200),pc := s.pc+4}

theorem at_inst748 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 748) :
    Path engine os.profile a.b [observe a.b.entry 187 s] s (inst748 s) := by
  apply wrapperAt e.geometry (size os _) ⟨187,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨187,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) (.gpr 19) 2200 false from rfl]
  evaluateScalar inst748
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst752 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.mem.read64 (reg s 19+2192)),pc := s.pc+4}

theorem at_inst752 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 752)
    (access : s.mem.canRead (reg s 19+2192) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 188 s] s (inst752 s) := by
  apply wrapperAt e.geometry (size os _) ⟨188,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨188,by decide⟩ = .ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 19) 2192) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst752
  all_goals try rfl

def inst756 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 27+reg s 1),pc := s.pc+4}

theorem at_inst756 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 756) :
    Path engine os.profile a.b [observe a.b.entry 189 s] s (inst756 s) := by
  apply wrapperAt e.geometry (size os _) ⟨189,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨189,by decide⟩ = .addSubShift .W64 .ADD (.gpr 1) (.gpr 27) (.gpr 1) .LSL 0 from rfl]
  evaluateScalar inst756
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst764 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+16)),pc := s.pc+4}

theorem at_inst764 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 764)
    (access : s.mem.canRead (reg s 19+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 191 s] s (inst764 s) := by
  apply wrapperAt e.geometry (size os _) ⟨191,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨191,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 16) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst764
  all_goals try rfl

def inst768 (s : Arm64.State) : Arm64.State :=
  if reg s 9 = 0 then {s with pc := s.pc+4} else {s with pc := s.pc+52}

theorem at_inst768 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 768) :
    Path engine os.profile a.b [observe a.b.entry 192 s] s (inst768 s) := by
  apply wrapperAt e.geometry (size os _) ⟨192,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨192,by decide⟩ = .cbz .W64 true (.gpr 9) 52 from rfl]
  evaluateScalar inst768
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

def inst772 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+72)),pc := s.pc+4}

theorem at_inst772 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 772)
    (access : s.mem.canRead (reg s 19+72) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 193 s] s (inst772 s) := by
  apply wrapperAt e.geometry (size os _) ⟨193,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨193,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 72) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst772
  all_goals try rfl

def inst776 (s : Arm64.State) : Arm64.State :=
  if (reg s 9).getLsbD 3 then {s with pc := s.pc+44} else {s with pc := s.pc+4}

theorem at_inst776 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 776) :
    Path engine os.profile a.b [observe a.b.entry 194 s] s (inst776 s) := by
  apply wrapperAt e.geometry (size os _) ⟨194,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨194,by decide⟩ = .tbz .W32 true (.gpr 9) 3 44 from rfl]
  evaluateScalar inst776
  all_goals try rfl

def inst780 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 1,pc := s.pc+4}

theorem at_inst780 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 780) :
    Path engine os.profile a.b [observe a.b.entry 195 s] s (inst780 s) := by
  apply wrapperAt e.geometry (size os _) ⟨195,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨195,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 1) 1 0 from rfl]
  evaluateScalar inst780
  all_goals try rfl

def inst784 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+160) (reg s 1),pc := s.pc+4}

theorem at_inst784 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 784)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+160) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 196 s] s (inst784 s) := by
  apply wrapperAt e.geometry (size os _) ⟨196,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨196,by decide⟩ = .str .X64 (.gpr 1) (.Offset .sp 160) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst784
  all_goals try rfl

def inst788 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.sp+160),pc := s.pc+4}

theorem at_inst788 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 788) :
    Path engine os.profile a.b [observe a.b.entry 197 s] s (inst788 s) := by
  apply wrapperAt e.geometry (size os _) ⟨197,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨197,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) .sp 160 false from rfl]
  evaluateScalar inst788
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst792 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+168),pc := s.pc+4}

theorem at_inst792 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 792) :
    Path engine os.profile a.b [observe a.b.entry 198 s] s (inst792 s) := by
  apply wrapperAt e.geometry (size os _) ⟨198,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨198,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 168 false from rfl]
  evaluateScalar inst792
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst800 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+168)),pc := s.pc+4}

theorem at_inst800 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 800)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+168) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 200 s] s (inst800 s) := by
  apply wrapperAt e.geometry (size os _) ⟨200,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨200,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 168) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst800
  all_goals try rfl

def inst804 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 19+reg s 0),pc := s.pc+4}

theorem at_inst804 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 804) :
    Path engine os.profile a.b [observe a.b.entry 201 s] s (inst804 s) := by
  apply wrapperAt e.geometry (size os _) ⟨201,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨201,by decide⟩ = .addSubShift .W64 .ADD (.gpr 0) (.gpr 19) (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst804
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst808 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 0+16)),pc := s.pc+4}

theorem at_inst808 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 808)
    (access : s.mem.canRead (reg s 0+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 202 s] s (inst808 s) := by
  apply wrapperAt e.geometry (size os _) ⟨202,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨202,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 16) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst808
  all_goals try rfl

def inst812 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (1#64) false).2,pc := s.pc+4}

theorem at_inst812 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 812) :
    Path engine os.profile a.b [observe a.b.entry 203 s] s (inst812 s) := by
  apply wrapperAt e.geometry (size os _) ⟨203,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨203,by decide⟩ = .addSubImm .W64 .ADDS .xzr (.gpr 9) 1 false from rfl]
  evaluateScalar inst812
  all_goals try rfl

def inst816 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+8} else {s with pc := s.pc+4}

theorem at_inst816 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 816) :
    Path engine os.profile a.b [observe a.b.entry 204 s] s (inst816 s) := by
  apply wrapperAt e.geometry (size os _) ⟨204,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨204,by decide⟩ = .bCond .EQ 8 from rfl]
  evaluateScalar inst816
  all_goals try rfl

def inst820 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 19+2296) (0),pc := s.pc+4}

theorem at_inst820 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 820)
    (access : s.mem.canWrite (reg s 19+2296) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 205 s] s (inst820 s) := by
  apply wrapperAt e.geometry (size os _) ⟨205,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨205,by decide⟩ = .str .X64 .xzr (.Offset (.gpr 19) 2296) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst820
  all_goals try rfl

def inst824 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 19),pc := s.pc+4}

theorem at_inst824 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 824) :
    Path engine os.profile a.b [observe a.b.entry 206 s] s (inst824 s) := by
  apply wrapperAt e.geometry (size os _) ⟨206,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨206,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0 from rfl]
  evaluateScalar inst824
  all_goals try rfl

def inst828 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 27+208),pc := s.pc+4}

theorem at_inst828 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 828) :
    Path engine os.profile a.b [observe a.b.entry 207 s] s (inst828 s) := by
  apply wrapperAt e.geometry (size os _) ⟨207,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨207,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) (.gpr 27) 208 false from rfl]
  evaluateScalar inst828
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst836 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 0,pc := s.pc+4}

theorem at_inst836 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 836) :
    Path engine os.profile a.b [observe a.b.entry 209 s] s (inst836 s) := by
  apply wrapperAt e.geometry (size os _) ⟨209,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨209,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 0 0 from rfl]
  evaluateScalar inst836
  all_goals try rfl

def inst840 (s : Arm64.State) : Arm64.State :=
  {s with sp := s.sp+48,pc := s.pc+4}

theorem at_inst840 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 840) :
    Path engine os.profile a.b [observe a.b.entry 210 s] s (inst840 s) := by
  apply wrapperAt e.geometry (size os _) ⟨210,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨210,by decide⟩ = .addSubImm .W64 .ADD .sp .sp 48 false from rfl]
  evaluateScalar inst840
  try rw [BitVec.add_comm]
  all_goals try rfl

end Quic.OnAck.ARM64
