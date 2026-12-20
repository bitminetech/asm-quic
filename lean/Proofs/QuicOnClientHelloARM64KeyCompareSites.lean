import Proofs.QuicOnClientHelloARM64KeyLoad

namespace Quic.OnClientHello.ARM64

open Arm64
open Quic.Baseline Quic.OnClientHello.Registered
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

def inst1584 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~29#64) true).2,pc := s.pc+4}

theorem at_inst1584 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1584) :
    Path engine os.profile a.b [observe a.b.entry 396 s] s (inst1584 s) := by
  apply wrapperAt e.geometry (size os _) ⟨396,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨396,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 9) 29 false from rfl]
  evaluateScalar inst1584
  all_goals try rfl

def inst1588 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+28} else {s with pc := s.pc+4}

theorem at_inst1588 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1588) :
    Path engine os.profile a.b [observe a.b.entry 397 s] s (inst1588 s) := by
  apply wrapperAt e.geometry (size os _) ⟨397,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨397,by decide⟩ = .bCond .NE 28 from rfl]
  evaluateScalar inst1588
  all_goals try rfl

def inst1592 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 1) (~~~32#64) true).2,pc := s.pc+4}

theorem at_inst1592 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1592) :
    Path engine os.profile a.b [observe a.b.entry 398 s] s (inst1592 s) := by
  apply wrapperAt e.geometry (size os _) ⟨398,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨398,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 1) 32 false from rfl]
  evaluateScalar inst1592
  all_goals try rfl

def inst1596 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+56} else {s with pc := s.pc+4}

theorem at_inst1596 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1596) :
    Path engine os.profile a.b [observe a.b.entry 399 s] s (inst1596 s) := by
  apply wrapperAt e.geometry (size os _) ⟨399,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨399,by decide⟩ = .bCond .NE 56 from rfl]
  evaluateScalar inst1596
  all_goals try rfl

def inst1616 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~23#64) true).2,pc := s.pc+4}

theorem at_inst1616 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1616) :
    Path engine os.profile a.b [observe a.b.entry 404 s] s (inst1616 s) := by
  apply wrapperAt e.geometry (size os _) ⟨404,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨404,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 9) 23 false from rfl]
  evaluateScalar inst1616
  all_goals try rfl

def inst1620 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+32} else {s with pc := s.pc+4}

theorem at_inst1620 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1620) :
    Path engine os.profile a.b [observe a.b.entry 405 s] s (inst1620 s) := by
  apply wrapperAt e.geometry (size os _) ⟨405,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨405,by decide⟩ = .bCond .NE 32 from rfl]
  evaluateScalar inst1620
  all_goals try rfl

def inst1624 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 26) (~~~29#64) true).2,pc := s.pc+4}

theorem at_inst1624 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1624) :
    Path engine os.profile a.b [observe a.b.entry 406 s] s (inst1624 s) := by
  apply wrapperAt e.geometry (size os _) ⟨406,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨406,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 26) 29 false from rfl]
  evaluateScalar inst1624
  all_goals try rfl

def inst1628 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+24} else {s with pc := s.pc+4}

theorem at_inst1628 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1628) :
    Path engine os.profile a.b [observe a.b.entry 407 s] s (inst1628 s) := by
  apply wrapperAt e.geometry (size os _) ⟨407,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨407,by decide⟩ = .bCond .EQ 24 from rfl]
  evaluateScalar inst1628
  all_goals try rfl

def inst1632 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 1) (~~~65#64) true).2,pc := s.pc+4}

theorem at_inst1632 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1632) :
    Path engine os.profile a.b [observe a.b.entry 408 s] s (inst1632 s) := by
  apply wrapperAt e.geometry (size os _) ⟨408,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨408,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 1) 65 false from rfl]
  evaluateScalar inst1632
  all_goals try rfl

def inst1636 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+16} else {s with pc := s.pc+4}

theorem at_inst1636 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1636) :
    Path engine os.profile a.b [observe a.b.entry 409 s] s (inst1636 s) := by
  apply wrapperAt e.geometry (size os _) ⟨409,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨409,by decide⟩ = .bCond .NE 16 from rfl]
  evaluateScalar inst1636
  all_goals try rfl

end Quic.OnClientHello.ARM64
