import Proofs.QuicPacketBuildARM64Moving

namespace Quic.PacketBuild.ARM64

open Arm64
open Quic.Baseline Quic.PacketBuild.Registered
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

def inst316 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 1 (reg s 1+1)).write 4 ((s.mem.read8 (reg s 1)).setWidth 64),pc := s.pc+4}

theorem at_inst316 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 316)
    (access : s.mem.canRead (reg s 1) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 79 s] s (inst316 s) := by
  apply wrapperAt e.geometry (size os _) ⟨79,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨79,by decide⟩ = .ldr .W32 .B8 false (.gpr 4) (.PostIndex (.gpr 1) 1) from rfl]
  change s.mem.canRead (s.regs.read 1#5) 1 = true at access
  evaluateScalar inst316
  all_goals try rfl

def inst320 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 0+1),mem := s.mem.write8 (reg s 0) ((reg s 4).setWidth 8),pc := s.pc+4}

theorem at_inst320 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 320)
    (access : s.mem.canWrite (reg s 0) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 80 s] s (inst320 s) := by
  apply wrapperAt e.geometry (size os _) ⟨80,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨80,by decide⟩ = .str .B8 (.gpr 4) (.PostIndex (.gpr 0) 1) from rfl]
  change s.mem.canWrite (s.regs.read 0#5) 1 = true at access
  evaluateScalar inst320
  all_goals try rfl

def inst324 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 0) (~~~(reg s 3)) true).2, pc := s.pc+4}

theorem at_inst324 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 324) :
    Path engine os.profile a.b [observe a.b.entry 81 s] s (inst324 s) := by
  apply wrapperAt e.geometry (size os _) ⟨81,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨81,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 0) (.gpr 3) .LSL 0 from rfl]
  evaluateScalar inst324
  all_goals try rfl

def inst328 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-12)} else {s with pc := s.pc+4}

theorem at_inst328 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 328) :
    Path engine os.profile a.b [observe a.b.entry 82 s] s (inst328 s) := by
  apply wrapperAt e.geometry (size os _) ⟨82,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨82,by decide⟩ = .bCond .NE (-12) from rfl]
  evaluateScalar inst328
  all_goals try rfl

theorem loopAt0 (j : VarField) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (loopPC j + 0))
    (access : s.mem.canRead (reg s 1) 1 = true) :
    Path engine os.profile a.b
      [⟨a.b.entry + BitVec.ofNat 64 (loopPC j + 0),4,(observe a.b.entry 79 s).data⟩] s (inst316 s) := by
  cases j
  · exact at_inst316 e f live pc access

theorem loopAt4 (j : VarField) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (loopPC j + 4))
    (access : s.mem.canWrite (reg s 0) 1 = true) :
    Path engine os.profile a.b
      [⟨a.b.entry + BitVec.ofNat 64 (loopPC j + 4),4,(observe a.b.entry 80 s).data⟩] s (inst320 s) := by
  cases j
  · exact at_inst320 e f live pc access

theorem loopAt8 (j : VarField) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (loopPC j + 8)) :
    Path engine os.profile a.b
      [⟨a.b.entry + BitVec.ofNat 64 (loopPC j + 8),4,(observe a.b.entry 81 s).data⟩] s (inst324 s) := by
  cases j
  · exact at_inst324 e f live pc

theorem loopAt12 (j : VarField) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (loopPC j + 12)) :
    Path engine os.profile a.b
      [⟨a.b.entry + BitVec.ofNat 64 (loopPC j + 12),4,(observe a.b.entry 82 s).data⟩] s (inst328 s) := by
  cases j
  · exact at_inst328 e f live pc

end Quic.PacketBuild.ARM64
