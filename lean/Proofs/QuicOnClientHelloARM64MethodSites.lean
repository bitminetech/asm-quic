import Proofs.QuicOnClientHelloARM64Suites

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

def inst420 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 21),pc := s.pc+4}

theorem at_inst420 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 420) :
    Path engine os.profile a.b [observe a.b.entry 105 s] s (inst420 s) := by
  apply wrapperAt e.geometry (size os _) ⟨105,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨105,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 21) .LSL 0 from rfl]
  evaluateScalar inst420
  all_goals try rfl

def inst424 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 22),pc := s.pc+4}

theorem at_inst424 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 424) :
    Path engine os.profile a.b [observe a.b.entry 106 s] s (inst424 s) := by
  apply wrapperAt e.geometry (size os _) ⟨106,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨106,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 22) .LSL 0 from rfl]
  evaluateScalar inst424
  all_goals try rfl

def inst428 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 0) (~~~reg s 1) true).2,pc := s.pc+4}

theorem at_inst428 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 428) :
    Path engine os.profile a.b [observe a.b.entry 107 s] s (inst428 s) := by
  apply wrapperAt e.geometry (size os _) ⟨107,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨107,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 0) (.gpr 1) .LSL 0 from rfl]
  evaluateScalar inst428
  all_goals try rfl

def inst432 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+1540} else {s with pc := s.pc+4}

theorem at_inst432 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 432) :
    Path engine os.profile a.b [observe a.b.entry 108 s] s (inst432 s) := by
  apply wrapperAt e.geometry (size os _) ⟨108,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨108,by decide⟩ = .bCond .CS 1540 from rfl]
  evaluateScalar inst432
  all_goals try rfl

def inst488 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 1) (~~~1#64) true).2,pc := s.pc+4}

theorem at_inst488 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 488) :
    Path engine os.profile a.b [observe a.b.entry 122 s] s (inst488 s) := by
  apply wrapperAt e.geometry (size os _) ⟨122,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨122,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 1) 1 false from rfl]
  evaluateScalar inst488
  all_goals try rfl

def inst492 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+1488} else {s with pc := s.pc+4}

theorem at_inst492 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 492) :
    Path engine os.profile a.b [observe a.b.entry 123 s] s (inst492 s) := by
  apply wrapperAt e.geometry (size os _) ⟨123,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨123,by decide⟩ = .bCond .NE 1488 from rfl]
  evaluateScalar inst492
  all_goals try rfl

def inst496 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 22),pc := s.pc+4}

theorem at_inst496 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 496) :
    Path engine os.profile a.b [observe a.b.entry 124 s] s (inst496 s) := by
  apply wrapperAt e.geometry (size os _) ⟨124,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨124,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 22) .LSL 0 from rfl]
  evaluateScalar inst496
  all_goals try rfl

def inst500 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 0) (~~~reg s 1) true).2,pc := s.pc+4}

theorem at_inst500 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 500) :
    Path engine os.profile a.b [observe a.b.entry 125 s] s (inst500 s) := by
  apply wrapperAt e.geometry (size os _) ⟨125,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨125,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 0) (.gpr 1) .LSL 0 from rfl]
  evaluateScalar inst500
  all_goals try rfl

def inst504 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+1468} else {s with pc := s.pc+4}

theorem at_inst504 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 504) :
    Path engine os.profile a.b [observe a.b.entry 126 s] s (inst504 s) := by
  apply wrapperAt e.geometry (size os _) ⟨126,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨126,by decide⟩ = .bCond .CS 1468 from rfl]
  evaluateScalar inst504
  all_goals try rfl

def inst560 (s : Arm64.State) : Arm64.State :=
  if reg s 1 = 0 then {s with pc := s.pc+4} else {s with pc := s.pc+1420}

theorem at_inst560 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 560) :
    Path engine os.profile a.b [observe a.b.entry 140 s] s (inst560 s) := by
  apply wrapperAt e.geometry (size os _) ⟨140,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨140,by decide⟩ = .cbz .W64 true (.gpr 1) 1420 from rfl]
  evaluateScalar inst560
  all_goals try rfl

def inst564 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 22),pc := s.pc+4}

theorem at_inst564 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 564) :
    Path engine os.profile a.b [observe a.b.entry 141 s] s (inst564 s) := by
  apply wrapperAt e.geometry (size os _) ⟨141,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨141,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 22) .LSL 0 from rfl]
  evaluateScalar inst564
  all_goals try rfl

def inst568 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 1 - reg s 0),pstate := (AddWithCarry64 (reg s 1) (~~~reg s 0) true).2,pc := s.pc+4}

theorem at_inst568 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 568) :
    Path engine os.profile a.b [observe a.b.entry 142 s] s (inst568 s) := by
  apply wrapperAt e.geometry (size os _) ⟨142,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨142,by decide⟩ = .addSubShift .W64 .SUBS (.gpr 2) (.gpr 1) (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst568
  have diff (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
    rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64), BitVec.add_comm (~~~y) x, BitVec.add_assoc]
  rw [diff]
  all_goals try rfl

def inst572 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+1400} else {s with pc := s.pc+4}

theorem at_inst572 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 572) :
    Path engine os.profile a.b [observe a.b.entry 143 s] s (inst572 s) := by
  apply wrapperAt e.geometry (size os _) ⟨143,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨143,by decide⟩ = .bCond .CC 1400 from rfl]
  evaluateScalar inst572
  all_goals try rfl

def inst576 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 2) (~~~2#64) true).2,pc := s.pc+4}

theorem at_inst576 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 576) :
    Path engine os.profile a.b [observe a.b.entry 144 s] s (inst576 s) := by
  apply wrapperAt e.geometry (size os _) ⟨144,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨144,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 2) 2 false from rfl]
  evaluateScalar inst576
  all_goals try rfl

def inst580 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+1392} else {s with pc := s.pc+4}

theorem at_inst580 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 580) :
    Path engine os.profile a.b [observe a.b.entry 145 s] s (inst580 s) := by
  apply wrapperAt e.geometry (size os _) ⟨145,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨145,by decide⟩ = .bCond .CC 1392 from rfl]
  evaluateScalar inst580
  all_goals try rfl

end Quic.OnClientHello.ARM64
