import Proofs.QuicOnEEARM64LoopAt

namespace Quic.OnEE.ARM64

open Arm64
open Quic.Baseline Quic.OnEE.Registered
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
  {s with pstate := (AddWithCarry64 (reg s 21) (~~~reg s 22) true).2,pc := s.pc+4}

theorem at_inst132 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 132) :
    Path engine os.profile a.b [observe a.b.entry 33 s] s (inst132 s) := by
  apply wrapperAt e.geometry (size os _) ⟨33,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨33,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 22) .LSL 0 from rfl]
  evaluateScalar inst132
  all_goals try rfl

def inst136 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+324} else {s with pc := s.pc+4}

theorem at_inst136 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 136) :
    Path engine os.profile a.b [observe a.b.entry 34 s] s (inst136 s) := by
  apply wrapperAt e.geometry (size os _) ⟨34,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨34,by decide⟩ = .bCond .CS 324 from rfl]
  evaluateScalar inst136
  all_goals try rfl

def inst460 (s : Arm64.State) : Arm64.State :=
  if (reg s 23).getLsbD 0 = false then {s with pc := s.pc+32} else {s with pc := s.pc+4}

theorem at_inst460 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 460) :
    Path engine os.profile a.b [observe a.b.entry 115 s] s (inst460 s) := by
  apply wrapperAt e.geometry (size os _) ⟨115,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨115,by decide⟩ = .tbz .W32 false (.gpr 23) 0 32 from rfl]
  evaluateScalar inst460
  all_goals try rfl

def inst464 (s : Arm64.State) : Arm64.State :=
  if (reg s 23).getLsbD 1 = false then {s with pc := s.pc+36} else {s with pc := s.pc+4}

theorem at_inst464 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 464) :
    Path engine os.profile a.b [observe a.b.entry 116 s] s (inst464 s) := by
  apply wrapperAt e.geometry (size os _) ⟨116,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨116,by decide⟩ = .tbz .W32 false (.gpr 23) 1 36 from rfl]
  evaluateScalar inst464
  all_goals try rfl

end Quic.OnEE.ARM64
