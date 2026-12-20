import Proofs.QuicFramesOutARM64ThroughSpace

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

def inst472 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+200)),pc := s.pc+4}

theorem at_inst472 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 472)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+200) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 118 s] s (inst472 s) := by
  apply wrapperAt e.geometry (size os _) ⟨118,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨118,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 200) from rfl]
  change s.mem.canRead (s.sp + 200#64) 8 = true at access
  evaluateScalar inst472
  all_goals try rfl

def inst476 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 19+reg s 0),pc := s.pc+4}

theorem at_inst476 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 476) :
    Path engine os.profile a.b [observe a.b.entry 119 s] s (inst476 s) := by
  apply wrapperAt e.geometry (size os _) ⟨119,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨119,by decide⟩ = .addSubShift .W64 .ADD (.gpr 0) (.gpr 19) (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst476
  all_goals rw [BitVec.add_comm]
  all_goals try rfl

def inst480 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 0)),pc := s.pc+4}

theorem at_inst480 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 480)
    (access : s.mem.canRead (reg s 0) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 120 s] s (inst480 s) := by
  apply wrapperAt e.geometry (size os _) ⟨120,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨120,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 0) from rfl]
  change s.mem.canRead (s.regs.read 0#5) 8 = true at access
  evaluateScalar inst480
  all_goals try rfl

def inst484 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 9 &&& 2).msb,z := (reg s 9 &&& 2) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst484 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 484) :
    Path engine os.profile a.b [observe a.b.entry 121 s] s (inst484 s) := by
  apply wrapperAt e.geometry (size os _) ⟨121,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨121,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 9) 2 from rfl]
  evaluateScalar inst484
  all_goals try rfl

def inst488 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+672} else {s with pc := s.pc+4}

theorem at_inst488 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 488) :
    Path engine os.profile a.b [observe a.b.entry 122 s] s (inst488 s) := by
  apply wrapperAt e.geometry (size os _) ⟨122,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨122,by decide⟩ = .bCond .NE 672 from rfl]
  evaluateScalar inst488
  all_goals try rfl

def inst520 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+200)),pc := s.pc+4}

theorem at_inst520 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 520)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+200) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 130 s] s (inst520 s) := by
  apply wrapperAt e.geometry (size os _) ⟨130,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨130,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 200) from rfl]
  change s.mem.canRead (s.sp + 200#64) 8 = true at access
  evaluateScalar inst520
  all_goals try rfl

def inst524 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 19+reg s 0),pc := s.pc+4}

theorem at_inst524 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 524) :
    Path engine os.profile a.b [observe a.b.entry 131 s] s (inst524 s) := by
  apply wrapperAt e.geometry (size os _) ⟨131,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨131,by decide⟩ = .addSubShift .W64 .ADD (.gpr 0) (.gpr 19) (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst524
  all_goals rw [BitVec.add_comm]
  all_goals try rfl

def inst528 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 0)),pc := s.pc+4}

theorem at_inst528 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 528)
    (access : s.mem.canRead (reg s 0) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 132 s] s (inst528 s) := by
  apply wrapperAt e.geometry (size os _) ⟨132,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨132,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 0) from rfl]
  change s.mem.canRead (s.regs.read 0#5) 8 = true at access
  evaluateScalar inst528
  all_goals try rfl

def inst532 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 9 &&& 2).msb,z := (reg s 9 &&& 2) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst532 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 532) :
    Path engine os.profile a.b [observe a.b.entry 133 s] s (inst532 s) := by
  apply wrapperAt e.geometry (size os _) ⟨133,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨133,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 9) 2 from rfl]
  evaluateScalar inst532
  all_goals try rfl

def inst536 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+12} else {s with pc := s.pc+4}

theorem at_inst536 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 536) :
    Path engine os.profile a.b [observe a.b.entry 134 s] s (inst536 s) := by
  apply wrapperAt e.geometry (size os _) ⟨134,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨134,by decide⟩ = .bCond .EQ 12 from rfl]
  evaluateScalar inst536
  all_goals try rfl

def inst540 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 9 &&& 4).msb,z := (reg s 9 &&& 4) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst540 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 540) :
    Path engine os.profile a.b [observe a.b.entry 135 s] s (inst540 s) := by
  apply wrapperAt e.geometry (size os _) ⟨135,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨135,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 9) 4 from rfl]
  evaluateScalar inst540
  all_goals try rfl

def inst544 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+616} else {s with pc := s.pc+4}

theorem at_inst544 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 544) :
    Path engine os.profile a.b [observe a.b.entry 136 s] s (inst544 s) := by
  apply wrapperAt e.geometry (size os _) ⟨136,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨136,by decide⟩ = .bCond .EQ 616 from rfl]
  evaluateScalar inst544
  all_goals try rfl

end Quic.FramesOut.ARM64
