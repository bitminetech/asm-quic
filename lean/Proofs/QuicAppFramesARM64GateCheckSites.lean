import Proofs.QuicAppFramesARM64ThroughGate

namespace Quic.AppFrames.ARM64

open Arm64
open Quic.Baseline Quic.AppFrames.Registered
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

def inst132 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+56)),pc := s.pc+4}

theorem at_inst132 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 132)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+56) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 33 s] s (inst132 s) := by
  apply wrapperAt e.geometry (size os _) ⟨33,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨33,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 56) from rfl]
  change s.mem.canRead (s.sp+56#64) 8 = true at access
  evaluateScalar inst132
  all_goals try rfl

def inst136 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+52} else {s with pc := s.pc+4}

theorem at_inst136 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 136) :
    Path engine os.profile a.b [observe a.b.entry 34 s] s (inst136 s) := by
  apply wrapperAt e.geometry (size os _) ⟨34,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨34,by decide⟩ = .cbz .W64 false (.gpr 0) 52 from rfl]
  evaluateScalar inst136
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

def inst244 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+56)),pc := s.pc+4}

theorem at_inst244 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 244)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+56) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 61 s] s (inst244 s) := by
  apply wrapperAt e.geometry (size os _) ⟨61,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨61,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 56) from rfl]
  change s.mem.canRead (s.sp+56#64) 8 = true at access
  evaluateScalar inst244
  all_goals try rfl

def inst248 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+40} else {s with pc := s.pc+4}

theorem at_inst248 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 248) :
    Path engine os.profile a.b [observe a.b.entry 62 s] s (inst248 s) := by
  apply wrapperAt e.geometry (size os _) ⟨62,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨62,by decide⟩ = .cbz .W64 false (.gpr 0) 40 from rfl]
  evaluateScalar inst248
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

def inst344 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+56)),pc := s.pc+4}

theorem at_inst344 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 344)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+56) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 86 s] s (inst344 s) := by
  apply wrapperAt e.geometry (size os _) ⟨86,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨86,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 56) from rfl]
  change s.mem.canRead (s.sp+56#64) 8 = true at access
  evaluateScalar inst344
  all_goals try rfl

def inst348 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+96} else {s with pc := s.pc+4}

theorem at_inst348 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 348) :
    Path engine os.profile a.b [observe a.b.entry 87 s] s (inst348 s) := by
  apply wrapperAt e.geometry (size os _) ⟨87,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨87,by decide⟩ = .cbz .W64 false (.gpr 0) 96 from rfl]
  evaluateScalar inst348
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

def inst500 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+56)),pc := s.pc+4}

theorem at_inst500 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 500)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+56) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 125 s] s (inst500 s) := by
  apply wrapperAt e.geometry (size os _) ⟨125,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨125,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 56) from rfl]
  change s.mem.canRead (s.sp+56#64) 8 = true at access
  evaluateScalar inst500
  all_goals try rfl

def inst504 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+100} else {s with pc := s.pc+4}

theorem at_inst504 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 504) :
    Path engine os.profile a.b [observe a.b.entry 126 s] s (inst504 s) := by
  apply wrapperAt e.geometry (size os _) ⟨126,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨126,by decide⟩ = .cbz .W64 false (.gpr 0) 100 from rfl]
  evaluateScalar inst504
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

def inst660 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+56)),pc := s.pc+4}

theorem at_inst660 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 660)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+56) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 165 s] s (inst660 s) := by
  apply wrapperAt e.geometry (size os _) ⟨165,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨165,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 56) from rfl]
  change s.mem.canRead (s.sp+56#64) 8 = true at access
  evaluateScalar inst660
  all_goals try rfl

def inst664 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+100} else {s with pc := s.pc+4}

theorem at_inst664 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 664) :
    Path engine os.profile a.b [observe a.b.entry 166 s] s (inst664 s) := by
  apply wrapperAt e.geometry (size os _) ⟨166,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨166,by decide⟩ = .cbz .W64 false (.gpr 0) 100 from rfl]
  evaluateScalar inst664
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

end Quic.AppFrames.ARM64
