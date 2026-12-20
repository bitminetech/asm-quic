import Proofs.QuicFramesOutARM64Branch
import Proofs.QuicFramesOutARM64Prepare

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

def inst256 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+72)),pc := s.pc+4}

theorem at_inst256 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 256)
    (access : s.mem.canRead (reg s 19+72) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 64 s] s (inst256 s) := by
  apply wrapperAt e.geometry (size os _) ⟨64,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨64,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 72) from rfl]
  change s.mem.canRead (s.regs.read 19#5+72#64) 8 = true at access
  evaluateScalar inst256
  all_goals try rfl

def inst260 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 9 &&& 512).msb,z := (reg s 9 &&& 512) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst260 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 260) :
    Path engine os.profile a.b [observe a.b.entry 65 s] s (inst260 s) := by
  apply wrapperAt e.geometry (size os _) ⟨65,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨65,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 9) 512 from rfl]
  evaluateScalar inst260
  all_goals try rfl

def inst264 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+896} else {s with pc := s.pc+4}

theorem at_inst264 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 264) :
    Path engine os.profile a.b [observe a.b.entry 66 s] s (inst264 s) := by
  apply wrapperAt e.geometry (size os _) ⟨66,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨66,by decide⟩ = .bCond .EQ 896 from rfl]
  evaluateScalar inst264
  all_goals try rfl

def inst268 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (reg s 22-reg s 21),pc := s.pc+4}

theorem at_inst268 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 268) :
    Path engine os.profile a.b [observe a.b.entry 67 s] s (inst268 s) := by
  apply wrapperAt e.geometry (size os _) ⟨67,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨67,by decide⟩ = .addSubShift .W64 .SUB (.gpr 10) (.gpr 22) (.gpr 21) .LSL 0 from rfl]
  evaluateScalar inst268
  have diff (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
    rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64),BitVec.add_comm (~~~y) x,BitVec.add_assoc]
  rw [diff]
  all_goals try rfl

def inst272 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~(24#64)) true).2,pc := s.pc+4}

theorem at_inst272 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 272) :
    Path engine os.profile a.b [observe a.b.entry 68 s] s (inst272 s) := by
  apply wrapperAt e.geometry (size os _) ⟨68,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨68,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 10) 24 false from rfl]
  evaluateScalar inst272
  all_goals try rfl

def inst276 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+884} else {s with pc := s.pc+4}

theorem at_inst276 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 276) :
    Path engine os.profile a.b [observe a.b.entry 69 s] s (inst276 s) := by
  apply wrapperAt e.geometry (size os _) ⟨69,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨69,by decide⟩ = .bCond .CC 884 from rfl]
  evaluateScalar inst276
  all_goals try rfl

end Quic.FramesOut.ARM64
