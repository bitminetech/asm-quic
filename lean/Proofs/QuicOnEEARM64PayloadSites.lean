import Proofs.QuicOnEEARM64ReadHeader

namespace Quic.OnEE.ARM64

open Arm64
open Quic.Baseline Quic.OnEE.Registered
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

private theorem difference (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
  rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64), BitVec.add_comm (~~~y) x, BitVec.add_assoc]

def inst308 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 22 - reg s 0),pc := s.pc+4}

theorem at_inst308 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 308) :
    Path engine os.profile a.b [observe a.b.entry 77 s] s (inst308 s) := by
  apply wrapperAt e.geometry (size os _) ⟨77,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨77,by decide⟩ = .addSubShift .W64 .SUB (.gpr 9) (.gpr 22) (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst308
  all_goals try rw [difference]
  all_goals try rfl

def inst312 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 1) (~~~reg s 9) true).2,pc := s.pc+4}

theorem at_inst312 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 312) :
    Path engine os.profile a.b [observe a.b.entry 78 s] s (inst312 s) := by
  apply wrapperAt e.geometry (size os _) ⟨78,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨78,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 1) (.gpr 9) .LSL 0 from rfl]
  evaluateScalar inst312
  all_goals try rfl

def inst316 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+168} else {s with pc := s.pc+4}

theorem at_inst316 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 316) :
    Path engine os.profile a.b [observe a.b.entry 79 s] s (inst316 s) := by
  apply wrapperAt e.geometry (size os _) ⟨79,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨79,by decide⟩ = .bCond .HI 168 from rfl]
  evaluateScalar inst316
  all_goals try rfl

def inst320 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 25 (reg s 0 + reg s 1),pc := s.pc+4}

theorem at_inst320 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 320) :
    Path engine os.profile a.b [observe a.b.entry 80 s] s (inst320 s) := by
  apply wrapperAt e.geometry (size os _) ⟨80,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨80,by decide⟩ = .addSubShift .W64 .ADD (.gpr 25) (.gpr 0) (.gpr 1) .LSL 0 from rfl]
  evaluateScalar inst320
  rw [BitVec.add_comm]
  all_goals try rfl

def inst324 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 25),pc := s.pc+4}

theorem at_inst324 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 324) :
    Path engine os.profile a.b [observe a.b.entry 81 s] s (inst324 s) := by
  apply wrapperAt e.geometry (size os _) ⟨81,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨81,by decide⟩ = .logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 25) .LSL 0 from rfl]
  evaluateScalar inst324
  all_goals try rfl

end Quic.OnEE.ARM64
