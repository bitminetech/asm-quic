import Proofs.QuicAppFramesARM64IndexFinish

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

def inst800 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+168)),pc := s.pc+4}

theorem at_inst800 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 800)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+168) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 200 s] s (inst800 s) := by
  apply wrapperAt e.geometry (size os _) ⟨200,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨200,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 168) from rfl]
  change s.mem.canRead (s.sp+168#64) 8 = true at access
  evaluateScalar inst800
  all_goals try rfl

def inst804 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 27 + reg s 0),pc := s.pc+4}

theorem at_inst804 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 804) :
    Path engine os.profile a.b [observe a.b.entry 201 s] s (inst804 s) := by
  apply wrapperAt e.geometry (size os _) ⟨201,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨201,by decide⟩ = .addSubShift .W64 .ADD (.gpr 0) (.gpr 27) (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst804
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst808 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 24 (s.mem.read64 (reg s 0+24)),pc := s.pc+4}

theorem at_inst808 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 808)
    (access : s.mem.canRead (reg s 0+24) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 202 s] s (inst808 s) := by
  apply wrapperAt e.geometry (size os _) ⟨202,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨202,by decide⟩ = .ldr .W64 .X64 false (.gpr 24) (.Offset (.gpr 0) 24) from rfl]
  change s.mem.canRead (s.regs.read 0#5+24#64) 8 = true at access
  evaluateScalar inst808
  all_goals try rfl

def inst812 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 0+32)),pc := s.pc+4}

theorem at_inst812 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 812)
    (access : s.mem.canRead (reg s 0+32) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 203 s] s (inst812 s) := by
  apply wrapperAt e.geometry (size os _) ⟨203,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨203,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 32) from rfl]
  change s.mem.canRead (s.regs.read 0#5+32#64) 8 = true at access
  evaluateScalar inst812
  all_goals try rfl

def inst816 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 9) 1 false).2,pc := s.pc+4}

theorem at_inst816 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 816) :
    Path engine os.profile a.b [observe a.b.entry 204 s] s (inst816 s) := by
  apply wrapperAt e.geometry (size os _) ⟨204,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨204,by decide⟩ = .addSubImm .W64 .ADDS .xzr (.gpr 9) 1 false from rfl]
  evaluateScalar inst816
  all_goals try rfl

def inst820 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+(-52)} else {s with pc := s.pc+4}

theorem at_inst820 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 820) :
    Path engine os.profile a.b [observe a.b.entry 205 s] s (inst820 s) := by
  apply wrapperAt e.geometry (size os _) ⟨205,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨205,by decide⟩ = .bCond .EQ (-52) from rfl]
  evaluateScalar inst820
  all_goals try rfl

end Quic.AppFrames.ARM64
