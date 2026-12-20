import Proofs.QuicOnClientHelloARM64InnerElement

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

def inst1076 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 1) (~~~772#64) true).2,pc := s.pc+4}

theorem at_inst1076 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1076) :
    Path engine os.profile a.b [observe a.b.entry 269 s] s (inst1076 s) := by
  apply wrapperAt e.geometry (size os _) ⟨269,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨269,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 1) 772 false from rfl]
  evaluateScalar inst1076
  all_goals try rfl

def inst1080 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-92)} else {s with pc := s.pc+4}

theorem at_inst1080 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1080) :
    Path engine os.profile a.b [observe a.b.entry 270 s] s (inst1080 s) := by
  apply wrapperAt e.geometry (size os _) ⟨270,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨270,by decide⟩ = .bCond .NE (-92) from rfl]
  evaluateScalar inst1080
  all_goals try rfl

def inst1084 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 23 (reg s 23 ||| 1),pc := s.pc+4}

theorem at_inst1084 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1084) :
    Path engine os.profile a.b [observe a.b.entry 271 s] s (inst1084 s) := by
  apply wrapperAt e.geometry (size os _) ⟨271,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨271,by decide⟩ = .logicalImm .W64 .ORR (.gpr 23) (.gpr 23) 1 from rfl]
  evaluateScalar inst1084
  all_goals try rfl

def inst1088 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+(-100)}

theorem at_inst1088 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1088) :
    Path engine os.profile a.b [observe a.b.entry 272 s] s (inst1088 s) := by
  apply wrapperAt e.geometry (size os _) ⟨272,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨272,by decide⟩ = .b (-100) from rfl]
  evaluateScalar inst1088
  all_goals try rfl

def inst1272 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 1) (~~~29#64) true).2,pc := s.pc+4}

theorem at_inst1272 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1272) :
    Path engine os.profile a.b [observe a.b.entry 318 s] s (inst1272 s) := by
  apply wrapperAt e.geometry (size os _) ⟨318,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨318,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 1) 29 false from rfl]
  evaluateScalar inst1272
  all_goals try rfl

def inst1276 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(8)} else {s with pc := s.pc+4}

theorem at_inst1276 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1276) :
    Path engine os.profile a.b [observe a.b.entry 319 s] s (inst1276 s) := by
  apply wrapperAt e.geometry (size os _) ⟨319,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨319,by decide⟩ = .bCond .NE (8) from rfl]
  evaluateScalar inst1276
  all_goals try rfl

def inst1280 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 23 (reg s 23 ||| 32),pc := s.pc+4}

theorem at_inst1280 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1280) :
    Path engine os.profile a.b [observe a.b.entry 320 s] s (inst1280 s) := by
  apply wrapperAt e.geometry (size os _) ⟨320,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨320,by decide⟩ = .logicalImm .W64 .ORR (.gpr 23) (.gpr 23) 32 from rfl]
  evaluateScalar inst1280
  all_goals try rfl

def inst1284 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 1) (~~~23#64) true).2,pc := s.pc+4}

theorem at_inst1284 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1284) :
    Path engine os.profile a.b [observe a.b.entry 321 s] s (inst1284 s) := by
  apply wrapperAt e.geometry (size os _) ⟨321,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨321,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 1) 23 false from rfl]
  evaluateScalar inst1284
  all_goals try rfl

def inst1288 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-104)} else {s with pc := s.pc+4}

theorem at_inst1288 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1288) :
    Path engine os.profile a.b [observe a.b.entry 322 s] s (inst1288 s) := by
  apply wrapperAt e.geometry (size os _) ⟨322,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨322,by decide⟩ = .bCond .NE (-104) from rfl]
  evaluateScalar inst1288
  all_goals try rfl

def inst1292 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 23 (reg s 23 ||| 64),pc := s.pc+4}

theorem at_inst1292 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1292) :
    Path engine os.profile a.b [observe a.b.entry 323 s] s (inst1292 s) := by
  apply wrapperAt e.geometry (size os _) ⟨323,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨323,by decide⟩ = .logicalImm .W64 .ORR (.gpr 23) (.gpr 23) 64 from rfl]
  evaluateScalar inst1292
  all_goals try rfl

def inst1296 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+(-112)}

theorem at_inst1296 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1296) :
    Path engine os.profile a.b [observe a.b.entry 324 s] s (inst1296 s) := by
  apply wrapperAt e.geometry (size os _) ⟨324,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨324,by decide⟩ = .b (-112) from rfl]
  evaluateScalar inst1296
  all_goals try rfl

end Quic.OnClientHello.ARM64
