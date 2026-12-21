import Proofs.QuicFramesOutARM64ThroughCopy

namespace Quic.FramesOut.ARM64

open Arm64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execLogicalImm,execBitfield,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,extendVal,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, *]))

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Arm64.State}

def inst796 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.mem.read64 (reg s 26+368)),pc := s.pc+4}

theorem at_inst796 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 796)
    (access : s.mem.canRead (reg s 26+368) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 199 s] s (inst796 s) := by
  apply wrapperAt e.geometry (size os _) ⟨199,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨199,by decide⟩ = .ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 26) 368) from rfl]
  change s.mem.canRead (s.regs.read 26#5+368#64) 8 = true at access
  evaluateScalar inst796
  all_goals try rfl

def inst800 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 27+reg s 1),pc := s.pc+4}

theorem at_inst800 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 800) :
    Path engine os.profile a.b [observe a.b.entry 200 s] s (inst800 s) := by
  apply wrapperAt e.geometry (size os _) ⟨200,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨200,by decide⟩ = .addSubShift .W64 .ADD (.gpr 1) (.gpr 27) (.gpr 1) .LSL 0 from rfl]
  evaluateScalar inst800
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst804 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 9 (s.mem.read64 (s.sp+80))).write 12 (s.mem.read64 (s.sp+80+8)),pc := s.pc+4}

theorem at_inst804 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 804)
    (al : s.spAligned = true) (lo : s.mem.canRead (s.sp+80) 8 = true)
    (hi : s.mem.canRead (s.sp+80+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 201 s] s (inst804 s) := by
  apply wrapperAt e.geometry (size os _) ⟨201,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨201,by decide⟩ = .ldp .W64 false (.gpr 9) (.gpr 12) (.Offset .sp 80) from rfl]
  try simp at lo
  try simp at hi
  evaluateScalar inst804
  all_goals try rfl

def inst808 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 1+reg s 9),pc := s.pc+4}

theorem at_inst808 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 808) :
    Path engine os.profile a.b [observe a.b.entry 202 s] s (inst808 s) := by
  apply wrapperAt e.geometry (size os _) ⟨202,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨202,by decide⟩ = .addSubShift .W64 .ADD (.gpr 1) (.gpr 1) (.gpr 9) .LSL 0 from rfl]
  evaluateScalar inst808
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst812 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 12),pc := s.pc+4}

theorem at_inst812 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 812) :
    Path engine os.profile a.b [observe a.b.entry 203 s] s (inst812 s) := by
  apply wrapperAt e.geometry (size os _) ⟨203,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨203,by decide⟩ = .logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 12) .LSL 0 from rfl]
  evaluateScalar inst812
  all_goals try rfl

def inst816 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+208) (reg s 2),pc := s.pc+4}

theorem at_inst816 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 816)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+208) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 204 s] s (inst816 s) := by
  apply wrapperAt e.geometry (size os _) ⟨204,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨204,by decide⟩ = .str .X64 (.gpr 2) (.Offset .sp 208) from rfl]
  change s.mem.canWrite (s.sp+208#64) 8 = true at access
  evaluateScalar inst816
  all_goals try rfl

def inst820 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 0+reg s 2),pc := s.pc+4}

theorem at_inst820 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 820) :
    Path engine os.profile a.b [observe a.b.entry 205 s] s (inst820 s) := by
  apply wrapperAt e.geometry (size os _) ⟨205,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨205,by decide⟩ = .addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0 from rfl]
  evaluateScalar inst820
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst824 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+216) (reg s 2),pc := s.pc+4}

theorem at_inst824 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 824)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+216) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 206 s] s (inst824 s) := by
  apply wrapperAt e.geometry (size os _) ⟨206,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨206,by decide⟩ = .str .X64 (.gpr 2) (.Offset .sp 216) from rfl]
  change s.mem.canWrite (s.sp+216#64) 8 = true at access
  evaluateScalar inst824
  all_goals try rfl

def inst828 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 0 ||| reg s 1),pc := s.pc+4}

theorem at_inst828 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 828) :
    Path engine os.profile a.b [observe a.b.entry 207 s] s (inst828 s) := by
  apply wrapperAt e.geometry (size os _) ⟨207,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨207,by decide⟩ = .logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0 from rfl]
  evaluateScalar inst828
  all_goals try rfl

def inst832 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 2 &&& 7).msb,z := (reg s 2 &&& 7) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst832 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 832) :
    Path engine os.profile a.b [observe a.b.entry 208 s] s (inst832 s) := by
  apply wrapperAt e.geometry (size os _) ⟨208,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨208,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 2) 7 from rfl]
  evaluateScalar inst832
  all_goals try rfl

def inst836 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem at_inst836 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 836) :
    Path engine os.profile a.b [observe a.b.entry 209 s] s (inst836 s) := by
  apply wrapperAt e.geometry (size os _) ⟨209,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨209,by decide⟩ = .bCond .NE 20 from rfl]
  evaluateScalar inst836
  all_goals try rfl

def inst840 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+208),pc := s.pc+4}

theorem at_inst840 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 840) :
    Path engine os.profile a.b [observe a.b.entry 210 s] s (inst840 s) := by
  apply wrapperAt e.geometry (size os _) ⟨210,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨210,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 208 false from rfl]
  evaluateScalar inst840
  all_goals try simp [BitVec.add_comm]
  all_goals try rfl

def inst848 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+216)),pc := s.pc+4}

theorem at_inst848 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 848)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+216) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 212 s] s (inst848 s) := by
  apply wrapperAt e.geometry (size os _) ⟨212,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨212,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 216) from rfl]
  change s.mem.canRead (s.sp+216#64) 8 = true at access
  evaluateScalar inst848
  all_goals try rfl

def inst852 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+52}

theorem at_inst852 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 852) :
    Path engine os.profile a.b [observe a.b.entry 213 s] s (inst852 s) := by
  apply wrapperAt e.geometry (size os _) ⟨213,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨213,by decide⟩ = .b 52 from rfl]
  evaluateScalar inst852
  all_goals try rfl

def inst856 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.mem.read64 (s.sp+208)),pc := s.pc+4}

theorem at_inst856 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 856)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+208) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 214 s] s (inst856 s) := by
  apply wrapperAt e.geometry (size os _) ⟨214,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨214,by decide⟩ = .ldr .W64 .X64 false (.gpr 2) (.Offset .sp 208) from rfl]
  change s.mem.canRead (s.sp+208#64) 8 = true at access
  evaluateScalar inst856
  all_goals try rfl

def inst904 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 0),pc := s.pc+4}

theorem at_inst904 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 904) :
    Path engine os.profile a.b [observe a.b.entry 226 s] s (inst904 s) := by
  apply wrapperAt e.geometry (size os _) ⟨226,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨226,by decide⟩ = .logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst904
  all_goals try rfl

end Quic.FramesOut.ARM64
