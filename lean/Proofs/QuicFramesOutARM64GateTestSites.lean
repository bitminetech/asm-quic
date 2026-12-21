import Proofs.QuicFramesOutARM64ThroughGate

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

def inst612 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+88)),pc := s.pc+4}

theorem at_inst612 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 612)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+88) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 153 s] s (inst612 s) := by
  apply wrapperAt e.geometry (size os _) ⟨153,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨153,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 88) from rfl]
  change s.mem.canRead (s.sp + 88#64) 8 = true at access
  evaluateScalar inst612
  all_goals try rfl

def inst616 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+336} else {s with pc := s.pc+4}

theorem at_inst616 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 616) :
    Path engine os.profile a.b [observe a.b.entry 154 s] s (inst616 s) := by
  apply wrapperAt e.geometry (size os _) ⟨154,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨154,by decide⟩ = .cbz .W64 false (.gpr 0) 336 from rfl]
  evaluateScalar inst616
  all_goals try rfl

def inst1112 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+88)),pc := s.pc+4}

theorem at_inst1112 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1112)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+88) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 278 s] s (inst1112 s) := by
  apply wrapperAt e.geometry (size os _) ⟨278,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨278,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 88) from rfl]
  change s.mem.canRead (s.sp + 88#64) 8 = true at access
  evaluateScalar inst1112
  all_goals try rfl

def inst1116 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+44} else {s with pc := s.pc+4}

theorem at_inst1116 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1116) :
    Path engine os.profile a.b [observe a.b.entry 279 s] s (inst1116 s) := by
  apply wrapperAt e.geometry (size os _) ⟨279,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨279,by decide⟩ = .cbz .W64 false (.gpr 0) 44 from rfl]
  evaluateScalar inst1116
  all_goals try rfl

end Quic.FramesOut.ARM64
