import Proofs.QuicOnEEARM64Extension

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

def inst328 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 24) (~~~16#64) true).2,pc := s.pc+4}

theorem at_inst328 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 328) :
    Path engine os.profile a.b [observe a.b.entry 82 s] s (inst328 s) := by
  apply wrapperAt e.geometry (size os _) ⟨82,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨82,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 24) 16 false from rfl]
  evaluateScalar inst328
  all_goals try rfl

def inst332 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+100} else {s with pc := s.pc+4}

theorem at_inst332 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 332) :
    Path engine os.profile a.b [observe a.b.entry 83 s] s (inst332 s) := by
  apply wrapperAt e.geometry (size os _) ⟨83,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨83,by decide⟩ = .bCond .NE 100 from rfl]
  evaluateScalar inst332
  all_goals try rfl

def inst336 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 1) (~~~9#64) true).2,pc := s.pc+4}

theorem at_inst336 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 336) :
    Path engine os.profile a.b [observe a.b.entry 84 s] s (inst336 s) := by
  apply wrapperAt e.geometry (size os _) ⟨84,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨84,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 1) 9 false from rfl]
  evaluateScalar inst336
  all_goals try rfl

def inst340 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+152} else {s with pc := s.pc+4}

theorem at_inst340 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 340) :
    Path engine os.profile a.b [observe a.b.entry 85 s] s (inst340 s) := by
  apply wrapperAt e.geometry (size os _) ⟨85,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨85,by decide⟩ = .bCond .NE 152 from rfl]
  evaluateScalar inst340
  all_goals try rfl

def inst432 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 24) (~~~57#64) true).2,pc := s.pc+4}

theorem at_inst432 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 432) :
    Path engine os.profile a.b [observe a.b.entry 108 s] s (inst432 s) := by
  apply wrapperAt e.geometry (size os _) ⟨108,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨108,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 24) 57 false from rfl]
  evaluateScalar inst432
  all_goals try rfl

def inst436 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-304)} else {s with pc := s.pc+4}

theorem at_inst436 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 436) :
    Path engine os.profile a.b [observe a.b.entry 109 s] s (inst436 s) := by
  apply wrapperAt e.geometry (size os _) ⟨109,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨109,by decide⟩ = .bCond .NE (-304) from rfl]
  evaluateScalar inst436
  all_goals try rfl

end Quic.OnEE.ARM64
