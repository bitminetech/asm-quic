import Proofs.QuicStreamTellARM64Prepare
import Proofs.QuicStreamTellARM64Return

namespace Quic.StreamTell.ARM64

open Arm64
open Quic.Baseline Quic.StreamTell.Registered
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

def inst64 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+48)),pc := s.pc+4}

theorem at_inst64 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 64)
    (access : s.mem.canRead (reg s 20+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 16 s] s (inst64 s) := by
  apply wrapperAt e.geometry (size os _) ⟨16,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨16,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 48) from rfl]
  change s.mem.canRead (s.regs.read 20#5+48#64) 8 = true at access
  evaluateScalar inst64
  all_goals try rfl

def inst68 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 9 &&& 2).msb,z := (reg s 9 &&& 2) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst68 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 68) :
    Path engine os.profile a.b [observe a.b.entry 17 s] s (inst68 s) := by
  apply wrapperAt e.geometry (size os _) ⟨17,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨17,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 9) 2 from rfl]
  evaluateScalar inst68
  all_goals try rfl

def inst72 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+156} else {s with pc := s.pc+4}

theorem at_inst72 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 72) :
    Path engine os.profile a.b [observe a.b.entry 18 s] s (inst72 s) := by
  apply wrapperAt e.geometry (size os _) ⟨18,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨18,by decide⟩ = .bCond .EQ 156 from rfl]
  evaluateScalar inst72
  all_goals try rfl

def inst76 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+32)),pc := s.pc+4}

theorem at_inst76 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 76)
    (access : s.mem.canRead (reg s 20+32) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 19 s] s (inst76 s) := by
  apply wrapperAt e.geometry (size os _) ⟨19,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨19,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 32) from rfl]
  change s.mem.canRead (s.regs.read 20#5+32#64) 8 = true at access
  evaluateScalar inst76
  all_goals try rfl

def inst80 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 9) 1 false).2,pc := s.pc+4}

theorem at_inst80 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 80) :
    Path engine os.profile a.b [observe a.b.entry 20 s] s (inst80 s) := by
  apply wrapperAt e.geometry (size os _) ⟨20,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨20,by decide⟩ = .addSubImm .W64 .ADDS .xzr (.gpr 9) 1 false from rfl]
  evaluateScalar inst80
  all_goals try rfl

def inst84 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+16} else {s with pc := s.pc+4}

theorem at_inst84 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 84) :
    Path engine os.profile a.b [observe a.b.entry 21 s] s (inst84 s) := by
  apply wrapperAt e.geometry (size os _) ⟨21,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨21,by decide⟩ = .bCond .NE 16 from rfl]
  evaluateScalar inst84
  all_goals try rfl

def inst88 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+48)),pc := s.pc+4}

theorem at_inst88 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 88)
    (access : s.mem.canRead (reg s 20+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 22 s] s (inst88 s) := by
  apply wrapperAt e.geometry (size os _) ⟨22,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨22,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 48) from rfl]
  change s.mem.canRead (s.regs.read 20#5+48#64) 8 = true at access
  evaluateScalar inst88
  all_goals try rfl

def inst92 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 9 &&& 1).msb,z := (reg s 9 &&& 1) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst92 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 92) :
    Path engine os.profile a.b [observe a.b.entry 23 s] s (inst92 s) := by
  apply wrapperAt e.geometry (size os _) ⟨23,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨23,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 9) 1 from rfl]
  evaluateScalar inst92
  all_goals try rfl

def inst96 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+132} else {s with pc := s.pc+4}

theorem at_inst96 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 96) :
    Path engine os.profile a.b [observe a.b.entry 24 s] s (inst96 s) := by
  apply wrapperAt e.geometry (size os _) ⟨24,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨24,by decide⟩ = .bCond .EQ 132 from rfl]
  evaluateScalar inst96
  all_goals try rfl

def inst228 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+48)),pc := s.pc+4}

theorem at_inst228 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 228)
    (access : s.mem.canRead (reg s 20+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 57 s] s (inst228 s) := by
  apply wrapperAt e.geometry (size os _) ⟨57,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨57,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 48) from rfl]
  change s.mem.canRead (s.regs.read 20#5+48#64) 8 = true at access
  evaluateScalar inst228
  all_goals try rfl

def inst232 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 9 &&& 2).msb,z := (reg s 9 &&& 2) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst232 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 232) :
    Path engine os.profile a.b [observe a.b.entry 58 s] s (inst232 s) := by
  apply wrapperAt e.geometry (size os _) ⟨58,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨58,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 9) 2 from rfl]
  evaluateScalar inst232
  all_goals try rfl

def inst236 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+828} else {s with pc := s.pc+4}

theorem at_inst236 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 236) :
    Path engine os.profile a.b [observe a.b.entry 59 s] s (inst236 s) := by
  apply wrapperAt e.geometry (size os _) ⟨59,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨59,by decide⟩ = .bCond .NE 828 from rfl]
  evaluateScalar inst236
  all_goals try rfl

def inst1064 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 0,pc := s.pc+4}

theorem at_inst1064 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1064) :
    Path engine os.profile a.b [observe a.b.entry 266 s] s (inst1064 s) := by
  apply wrapperAt e.geometry (size os _) ⟨266,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨266,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 0 0 from rfl]
  evaluateScalar inst1064
  all_goals try rfl

end Quic.StreamTell.ARM64
