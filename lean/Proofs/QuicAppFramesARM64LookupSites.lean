import Proofs.QuicAppFramesARM64Controls

namespace Quic.AppFrames.ARM64

open Arm64
open Quic.Baseline Quic.AppFrames.Registered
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

def inst764 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 24 (s.mem.read64 (reg s 19+2184)),pc := s.pc+4}

theorem at_inst764 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 764)
    (access : s.mem.canRead (reg s 19+2184) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 191 s] s (inst764 s) := by
  apply wrapperAt e.geometry (size os _) ⟨191,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨191,by decide⟩ = .ldr .W64 .X64 false (.gpr 24) (.Offset (.gpr 19) 2184) from rfl]
  change s.mem.canRead (s.regs.read 19#5+2184#64) 8 = true at access
  evaluateScalar inst764
  all_goals try rfl

def inst768 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 24) 1 false).2,pc := s.pc+4}

theorem at_inst768 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 768) :
    Path engine os.profile a.b [observe a.b.entry 192 s] s (inst768 s) := by
  apply wrapperAt e.geometry (size os _) ⟨192,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨192,by decide⟩ = .addSubImm .W64 .ADDS .xzr (.gpr 24) 1 false from rfl]
  evaluateScalar inst768
  all_goals try rfl

def inst772 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+120} else {s with pc := s.pc+4}

theorem at_inst772 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 772) :
    Path engine os.profile a.b [observe a.b.entry 193 s] s (inst772 s) := by
  apply wrapperAt e.geometry (size os _) ⟨193,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨193,by decide⟩ = .bCond .EQ 120 from rfl]
  evaluateScalar inst772
  all_goals try rfl

end Quic.AppFrames.ARM64
