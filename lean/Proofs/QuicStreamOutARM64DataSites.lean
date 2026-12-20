import Proofs.QuicStreamOutARM64DataAt

namespace Quic.StreamOut.ARM64

open Arm64
open Quic.Baseline Quic.StreamOut.Registered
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

def inst816 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+48)),pc := s.pc+4}

theorem at_inst816 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 816)
    (access : s.mem.canRead (reg s 20+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 204 s] s (inst816 s) := by
  apply wrapperAt e.geometry (size os _) ⟨204,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨204,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 48) from rfl]
  change s.mem.canRead (s.regs.read 20#5+48#64) 8 = true at access
  evaluateScalar inst816
  all_goals try rfl

def inst820 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 9 &&& 2048).msb,z := (reg s 9 &&& 2048) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst820 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 820) :
    Path engine os.profile a.b [observe a.b.entry 205 s] s (inst820 s) := by
  apply wrapperAt e.geometry (size os _) ⟨205,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨205,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 9) 2048 from rfl]
  evaluateScalar inst820
  all_goals try rfl

def inst824 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+392} else {s with pc := s.pc+4}

theorem at_inst824 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 824) :
    Path engine os.profile a.b [observe a.b.entry 206 s] s (inst824 s) := by
  apply wrapperAt e.geometry (size os _) ⟨206,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨206,by decide⟩ = .bCond .NE 392 from rfl]
  evaluateScalar inst824
  all_goals try rfl

def inst912 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+48)),pc := s.pc+4}

theorem at_inst912 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 912)
    (access : s.mem.canRead (reg s 20+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 228 s] s (inst912 s) := by
  apply wrapperAt e.geometry (size os _) ⟨228,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨228,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 48) from rfl]
  change s.mem.canRead (s.regs.read 20#5+48#64) 8 = true at access
  evaluateScalar inst912
  all_goals try rfl

def inst916 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 9 &&& 128).msb,z := (reg s 9 &&& 128) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst916 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 916) :
    Path engine os.profile a.b [observe a.b.entry 229 s] s (inst916 s) := by
  apply wrapperAt e.geometry (size os _) ⟨229,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨229,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 9) 128 from rfl]
  evaluateScalar inst916
  all_goals try rfl

def inst920 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+48} else {s with pc := s.pc+4}

theorem at_inst920 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 920) :
    Path engine os.profile a.b [observe a.b.entry 230 s] s (inst920 s) := by
  apply wrapperAt e.geometry (size os _) ⟨230,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨230,by decide⟩ = .bCond .EQ 48 from rfl]
  evaluateScalar inst920
  all_goals try rfl

end Quic.StreamOut.ARM64
