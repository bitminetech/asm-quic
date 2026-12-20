import Proofs.QuicFramesOutARM64Boundary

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

def inst76 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+8)),pc := s.pc+4}

theorem at_inst76 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 76)
    (access : s.mem.canRead (reg s 19+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 19 s] s (inst76 s) := by
  apply wrapperAt e.geometry (size os _) ⟨19,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨19,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8) from rfl]
  change s.mem.canRead (s.regs.read 19#5+8#64) 8 = true at access
  evaluateScalar inst76
  all_goals try rfl

def inst80 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~(3#64)) true).2,pc := s.pc+4}

theorem at_inst80 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 80) :
    Path engine os.profile a.b [observe a.b.entry 20 s] s (inst80 s) := by
  apply wrapperAt e.geometry (size os _) ⟨20,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨20,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 9) 3 false from rfl]
  evaluateScalar inst80
  all_goals try rfl

def inst84 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+172} else {s with pc := s.pc+4}

theorem at_inst84 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 84) :
    Path engine os.profile a.b [observe a.b.entry 21 s] s (inst84 s) := by
  apply wrapperAt e.geometry (size os _) ⟨21,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨21,by decide⟩ = .bCond .EQ 172 from rfl]
  evaluateScalar inst84
  all_goals try rfl

def inst88 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 26+72)),pc := s.pc+4}

theorem at_inst88 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 88)
    (access : s.mem.canRead (reg s 26+72) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 22 s] s (inst88 s) := by
  apply wrapperAt e.geometry (size os _) ⟨22,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨22,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 26) 72) from rfl]
  change s.mem.canRead (s.regs.read 26#5+72#64) 8 = true at access
  evaluateScalar inst88
  all_goals try rfl

def inst92 (s : Arm64.State) : Arm64.State :=
  if reg s 9 = 0 then {s with pc := s.pc+472} else {s with pc := s.pc+4}

theorem at_inst92 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 92) :
    Path engine os.profile a.b [observe a.b.entry 23 s] s (inst92 s) := by
  apply wrapperAt e.geometry (size os _) ⟨23,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨23,by decide⟩ = .cbz .W64 false (.gpr 9) 472 from rfl]
  evaluateScalar inst92
  all_goals try rfl

end Quic.FramesOut.ARM64
