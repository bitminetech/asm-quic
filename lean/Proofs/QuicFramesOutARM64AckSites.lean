import Proofs.QuicFramesOutAckPlan
import Proofs.QuicFramesOutARM64Phase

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

def inst96 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 26+40)),pc := s.pc+4}

theorem at_inst96 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 96)
    (access : s.mem.canRead (reg s 26+40) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 24 s] s (inst96 s) := by
  apply wrapperAt e.geometry (size os _) ⟨24,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨24,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 26) 40) from rfl]
  change s.mem.canRead (s.regs.read 26#5+40#64) 8 = true at access
  evaluateScalar inst96
  all_goals try rfl

def inst100 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 26)),pc := s.pc+4}

theorem at_inst100 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 100)
    (access : s.mem.canRead (reg s 26) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 25 s] s (inst100 s) := by
  apply wrapperAt e.geometry (size os _) ⟨25,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨25,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 26) 0) from rfl]
  change s.mem.canRead (s.regs.read 26#5) 8 = true at access
  evaluateScalar inst100
  all_goals try rfl

def inst104 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 10 &&& 16).msb,z := (reg s 10 &&& 16) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst104 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 104) :
    Path engine os.profile a.b [observe a.b.entry 26 s] s (inst104 s) := by
  apply wrapperAt e.geometry (size os _) ⟨26,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨26,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 10) 16 from rfl]
  evaluateScalar inst104
  all_goals try rfl

def inst108 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+68} else {s with pc := s.pc+4}

theorem at_inst108 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 108) :
    Path engine os.profile a.b [observe a.b.entry 27 s] s (inst108 s) := by
  apply wrapperAt e.geometry (size os _) ⟨27,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨27,by decide⟩ = .bCond .NE 68 from rfl]
  evaluateScalar inst108
  all_goals try rfl

def inst112 (s : Arm64.State) : Arm64.State :=
  if reg s 9 = 0 then {s with pc := s.pc+452} else {s with pc := s.pc+4}

theorem at_inst112 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 112) :
    Path engine os.profile a.b [observe a.b.entry 28 s] s (inst112 s) := by
  apply wrapperAt e.geometry (size os _) ⟨28,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨28,by decide⟩ = .cbz .W64 false (.gpr 9) 452 from rfl]
  evaluateScalar inst112
  all_goals try rfl

def inst116 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 20) (~~~(2#64)) true).2,pc := s.pc+4}

theorem at_inst116 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 116) :
    Path engine os.profile a.b [observe a.b.entry 29 s] s (inst116 s) := by
  apply wrapperAt e.geometry (size os _) ⟨29,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨29,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 20) 2 false from rfl]
  evaluateScalar inst116
  all_goals try rfl

def inst120 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+56} else {s with pc := s.pc+4}

theorem at_inst120 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 120) :
    Path engine os.profile a.b [observe a.b.entry 30 s] s (inst120 s) := by
  apply wrapperAt e.geometry (size os _) ⟨30,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨30,by decide⟩ = .bCond .NE 56 from rfl]
  evaluateScalar inst120
  all_goals try rfl

def inst124 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 26+48)),pc := s.pc+4}

theorem at_inst124 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 124)
    (access : s.mem.canRead (reg s 26+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 31 s] s (inst124 s) := by
  apply wrapperAt e.geometry (size os _) ⟨31,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨31,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 26) 48) from rfl]
  change s.mem.canRead (s.regs.read 26#5+48#64) 8 = true at access
  evaluateScalar inst124
  all_goals try rfl

def inst128 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 11 (s.mem.read64 (reg s 27+208)),pc := s.pc+4}

theorem at_inst128 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 128)
    (access : s.mem.canRead (reg s 27+208) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 32 s] s (inst128 s) := by
  apply wrapperAt e.geometry (size os _) ⟨32,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨32,by decide⟩ = .ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 27) 208) from rfl]
  change s.mem.canRead (s.regs.read 27#5+208#64) 8 = true at access
  evaluateScalar inst128
  all_goals try rfl

def inst132 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 11) (~~~(reg s 10)) true).2,pc := s.pc+4}

theorem at_inst132 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 132) :
    Path engine os.profile a.b [observe a.b.entry 33 s] s (inst132 s) := by
  apply wrapperAt e.geometry (size os _) ⟨33,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨33,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst132
  all_goals try rfl

def inst136 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+40} else {s with pc := s.pc+4}

theorem at_inst136 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 136) :
    Path engine os.profile a.b [observe a.b.entry 34 s] s (inst136 s) := by
  apply wrapperAt e.geometry (size os _) ⟨34,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨34,by decide⟩ = .bCond .CS 40 from rfl]
  evaluateScalar inst136
  all_goals try rfl

end Quic.FramesOut.ARM64
