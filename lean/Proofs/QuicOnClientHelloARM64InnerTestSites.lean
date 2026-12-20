import Proofs.QuicOnClientHelloARM64InnerStart

namespace Quic.OnClientHello.ARM64.Inner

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

def inst988 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 0) (~~~reg s 25) true).2,pc := s.pc+4}

theorem at_inst988 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 988) :
    Path engine os.profile a.b [observe a.b.entry 247 s] s (inst988 s) := by
  apply wrapperAt e.geometry (size os _) ⟨247,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨247,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 0) (.gpr 25) .LSL 0 from rfl]
  evaluateScalar inst988
  all_goals try rfl

def inst992 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+(-332)} else {s with pc := s.pc+4}

theorem at_inst992 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 992) :
    Path engine os.profile a.b [observe a.b.entry 248 s] s (inst992 s) := by
  apply wrapperAt e.geometry (size os _) ⟨248,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨248,by decide⟩ = .bCond .CS (-332) from rfl]
  evaluateScalar inst992
  all_goals try rfl

def inst996 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 25),pc := s.pc+4}

theorem at_inst996 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 996) :
    Path engine os.profile a.b [observe a.b.entry 249 s] s (inst996 s) := by
  apply wrapperAt e.geometry (size os _) ⟨249,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨249,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 25) .LSL 0 from rfl]
  evaluateScalar inst996
  all_goals try rfl

def inst1184 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 0) (~~~reg s 25) true).2,pc := s.pc+4}

theorem at_inst1184 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1184) :
    Path engine os.profile a.b [observe a.b.entry 296 s] s (inst1184 s) := by
  apply wrapperAt e.geometry (size os _) ⟨296,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨296,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 0) (.gpr 25) .LSL 0 from rfl]
  evaluateScalar inst1184
  all_goals try rfl

def inst1188 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+(-528)} else {s with pc := s.pc+4}

theorem at_inst1188 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1188) :
    Path engine os.profile a.b [observe a.b.entry 297 s] s (inst1188 s) := by
  apply wrapperAt e.geometry (size os _) ⟨297,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨297,by decide⟩ = .bCond .CS (-528) from rfl]
  evaluateScalar inst1188
  all_goals try rfl

def inst1192 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 25),pc := s.pc+4}

theorem at_inst1192 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1192) :
    Path engine os.profile a.b [observe a.b.entry 298 s] s (inst1192 s) := by
  apply wrapperAt e.geometry (size os _) ⟨298,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨298,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 25) .LSL 0 from rfl]
  evaluateScalar inst1192
  all_goals try rfl

def inst1392 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 0) (~~~reg s 25) true).2,pc := s.pc+4}

theorem at_inst1392 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1392) :
    Path engine os.profile a.b [observe a.b.entry 348 s] s (inst1392 s) := by
  apply wrapperAt e.geometry (size os _) ⟨348,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨348,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 0) (.gpr 25) .LSL 0 from rfl]
  evaluateScalar inst1392
  all_goals try rfl

def inst1396 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+(-736)} else {s with pc := s.pc+4}

theorem at_inst1396 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1396) :
    Path engine os.profile a.b [observe a.b.entry 349 s] s (inst1396 s) := by
  apply wrapperAt e.geometry (size os _) ⟨349,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨349,by decide⟩ = .bCond .CS (-736) from rfl]
  evaluateScalar inst1396
  all_goals try rfl

def inst1400 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 25),pc := s.pc+4}

theorem at_inst1400 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1400) :
    Path engine os.profile a.b [observe a.b.entry 350 s] s (inst1400 s) := by
  apply wrapperAt e.geometry (size os _) ⟨350,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨350,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 25) .LSL 0 from rfl]
  evaluateScalar inst1400
  all_goals try rfl

end Quic.OnClientHello.ARM64.Inner
