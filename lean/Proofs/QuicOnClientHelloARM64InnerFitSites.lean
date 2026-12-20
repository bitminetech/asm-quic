import Proofs.QuicOnClientHelloARM64InnerSize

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

def inst976 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 25 (reg s 0 + reg s 1),pc := s.pc+4}

theorem at_inst976 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 976) :
    Path engine os.profile a.b [observe a.b.entry 244 s] s (inst976 s) := by
  apply wrapperAt e.geometry (size os _) ⟨244,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨244,by decide⟩ = .addSubShift .W64 .ADD (.gpr 25) (.gpr 0) (.gpr 1) .LSL 0 from rfl]
  evaluateScalar inst976
  rw [BitVec.add_comm]
  all_goals try rfl

def inst980 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 25) (~~~reg s 21) true).2,pc := s.pc+4}

theorem at_inst980 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 980) :
    Path engine os.profile a.b [observe a.b.entry 245 s] s (inst980 s) := by
  apply wrapperAt e.geometry (size os _) ⟨245,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨245,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 25) (.gpr 21) .LSL 0 from rfl]
  evaluateScalar inst980
  all_goals try rfl

def inst984 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+988} else {s with pc := s.pc+4}

theorem at_inst984 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 984) :
    Path engine os.profile a.b [observe a.b.entry 246 s] s (inst984 s) := by
  apply wrapperAt e.geometry (size os _) ⟨246,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨246,by decide⟩ = .bCond .NE 988 from rfl]
  evaluateScalar inst984
  all_goals try rfl

def inst1172 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 25 (reg s 0 + reg s 1),pc := s.pc+4}

theorem at_inst1172 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1172) :
    Path engine os.profile a.b [observe a.b.entry 293 s] s (inst1172 s) := by
  apply wrapperAt e.geometry (size os _) ⟨293,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨293,by decide⟩ = .addSubShift .W64 .ADD (.gpr 25) (.gpr 0) (.gpr 1) .LSL 0 from rfl]
  evaluateScalar inst1172
  rw [BitVec.add_comm]
  all_goals try rfl

def inst1176 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 25) (~~~reg s 21) true).2,pc := s.pc+4}

theorem at_inst1176 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1176) :
    Path engine os.profile a.b [observe a.b.entry 294 s] s (inst1176 s) := by
  apply wrapperAt e.geometry (size os _) ⟨294,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨294,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 25) (.gpr 21) .LSL 0 from rfl]
  evaluateScalar inst1176
  all_goals try rfl

def inst1180 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+792} else {s with pc := s.pc+4}

theorem at_inst1180 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1180) :
    Path engine os.profile a.b [observe a.b.entry 295 s] s (inst1180 s) := by
  apply wrapperAt e.geometry (size os _) ⟨295,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨295,by decide⟩ = .bCond .NE 792 from rfl]
  evaluateScalar inst1180
  all_goals try rfl

def inst1380 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 25 (reg s 0 + reg s 1),pc := s.pc+4}

theorem at_inst1380 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1380) :
    Path engine os.profile a.b [observe a.b.entry 345 s] s (inst1380 s) := by
  apply wrapperAt e.geometry (size os _) ⟨345,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨345,by decide⟩ = .addSubShift .W64 .ADD (.gpr 25) (.gpr 0) (.gpr 1) .LSL 0 from rfl]
  evaluateScalar inst1380
  rw [BitVec.add_comm]
  all_goals try rfl

def inst1384 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 25) (~~~reg s 21) true).2,pc := s.pc+4}

theorem at_inst1384 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1384) :
    Path engine os.profile a.b [observe a.b.entry 346 s] s (inst1384 s) := by
  apply wrapperAt e.geometry (size os _) ⟨346,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨346,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 25) (.gpr 21) .LSL 0 from rfl]
  evaluateScalar inst1384
  all_goals try rfl

def inst1388 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+584} else {s with pc := s.pc+4}

theorem at_inst1388 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1388) :
    Path engine os.profile a.b [observe a.b.entry 347 s] s (inst1388 s) := by
  apply wrapperAt e.geometry (size os _) ⟨347,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨347,by decide⟩ = .bCond .NE 584 from rfl]
  evaluateScalar inst1388
  all_goals try rfl

end Quic.OnClientHello.ARM64.Inner
