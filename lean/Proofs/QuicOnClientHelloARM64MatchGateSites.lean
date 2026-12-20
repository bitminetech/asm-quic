import Proofs.QuicOnClientHelloARM64CopyAll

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

def inst1660 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 21) (~~~reg s 0) true).2,pc := s.pc+4}

theorem at_inst1660 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1660) :
    Path engine os.profile a.b [observe a.b.entry 415 s] s (inst1660 s) := by
  apply wrapperAt e.geometry (size os _) ⟨415,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨415,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst1660
  all_goals try rfl

def inst1664 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+308} else {s with pc := s.pc+4}

theorem at_inst1664 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1664) :
    Path engine os.profile a.b [observe a.b.entry 416 s] s (inst1664 s) := by
  apply wrapperAt e.geometry (size os _) ⟨416,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨416,by decide⟩ = .bCond .CC 308 from rfl]
  evaluateScalar inst1664
  all_goals try rfl

private theorem difference (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
  rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64), BitVec.add_comm (~~~y) x, BitVec.add_assoc]

def inst1668 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 21 - reg s 0),pc := s.pc+4}

theorem at_inst1668 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1668) :
    Path engine os.profile a.b [observe a.b.entry 417 s] s (inst1668 s) := by
  apply wrapperAt e.geometry (size os _) ⟨417,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨417,by decide⟩ = .addSubShift .W64 .SUB (.gpr 9) (.gpr 21) (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst1668
  all_goals try rw [difference]
  all_goals try rfl

def inst1672 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~4080#64) true).2,pc := s.pc+4}

theorem at_inst1672 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1672) :
    Path engine os.profile a.b [observe a.b.entry 418 s] s (inst1672 s) := by
  apply wrapperAt e.geometry (size os _) ⟨418,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨418,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 9) 4080 false from rfl]
  evaluateScalar inst1672
  all_goals try rfl

def inst1676 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+296} else {s with pc := s.pc+4}

theorem at_inst1676 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1676) :
    Path engine os.profile a.b [observe a.b.entry 419 s] s (inst1676 s) := by
  apply wrapperAt e.geometry (size os _) ⟨419,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨419,by decide⟩ = .bCond .HI 296 from rfl]
  evaluateScalar inst1676
  all_goals try rfl

def inst1760 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 21 - reg s 0),pc := s.pc+4}

theorem at_inst1760 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1760) :
    Path engine os.profile a.b [observe a.b.entry 440 s] s (inst1760 s) := by
  apply wrapperAt e.geometry (size os _) ⟨440,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨440,by decide⟩ = .addSubShift .W64 .SUB (.gpr 9) (.gpr 21) (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst1760
  all_goals try rw [difference]
  all_goals try rfl

def inst1764 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~4080#64) true).2,pc := s.pc+4}

theorem at_inst1764 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1764) :
    Path engine os.profile a.b [observe a.b.entry 441 s] s (inst1764 s) := by
  apply wrapperAt e.geometry (size os _) ⟨441,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨441,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 9) 4080 false from rfl]
  evaluateScalar inst1764
  all_goals try rfl

def inst1768 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+204} else {s with pc := s.pc+4}

theorem at_inst1768 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1768) :
    Path engine os.profile a.b [observe a.b.entry 442 s] s (inst1768 s) := by
  apply wrapperAt e.geometry (size os _) ⟨442,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨442,by decide⟩ = .bCond .HI 204 from rfl]
  evaluateScalar inst1768
  all_goals try rfl

end Quic.OnClientHello.ARM64
