import Proofs.QuicOnAckARM64SaveFrame

namespace Quic.OnAck.ARM64

open Arm64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execLogicalImm,execBitfield,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,Arm64.State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,extendVal,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,Arm64.State.readReg,Arm64.State.readReg64,Arm64.State.writeReg,
    Arm64.State.writeReg64,Arm64.State.setMem,Arm64.State.advancePC,Arm64.State.setPC,reg,Arm64.State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, *]))

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Arm64.State}

def inst408 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+(-84)} else {s with pc := s.pc+4}

theorem at_inst408 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 408) :
    Path engine os.profile a.b [observe a.b.entry 102 s] s (inst408 s) := by
  apply wrapperAt e.geometry (size os _) ⟨102,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨102,by decide⟩ = .bCond .CS (-84) from rfl]
  evaluateScalar inst408
  all_goals try rfl

def inst412 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 12 (reg s 21+(reg s 11 <<< 4)),pc := s.pc+4}

theorem at_inst412 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 412) :
    Path engine os.profile a.b [observe a.b.entry 103 s] s (inst412 s) := by
  apply wrapperAt e.geometry (size os _) ⟨103,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨103,by decide⟩ = .addSubShift .W64 .ADD (.gpr 12) (.gpr 21) (.gpr 11) .LSL 4 from rfl]
  evaluateScalar inst412
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst416 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 13 (s.mem.read64 (reg s 12))).write 14 (s.mem.read64 (reg s 12+0+8)),pc := s.pc+4}

theorem at_inst416 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 416)
    (lo : s.mem.canRead (reg s 12) 8 = true) (hi : s.mem.canRead (reg s 12+0+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 104 s] s (inst416 s) := by
  apply wrapperAt e.geometry (size os _) ⟨104,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨104,by decide⟩ = .ldp .W64 false (.gpr 13) (.gpr 14) (.Offset (.gpr 12) 0) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo hi
  evaluateScalar inst416
  all_goals try rfl

def inst420 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 11 (reg s 11+1),pc := s.pc+4}

theorem at_inst420 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 420) :
    Path engine os.profile a.b [observe a.b.entry 105 s] s (inst420 s) := by
  apply wrapperAt e.geometry (size os _) ⟨105,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨105,by decide⟩ = .addSubImm .W64 .ADD (.gpr 11) (.gpr 11) 1 false from rfl]
  evaluateScalar inst420
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst424 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~(reg s 13)) true).2,pc := s.pc+4}

theorem at_inst424 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 424) :
    Path engine os.profile a.b [observe a.b.entry 106 s] s (inst424 s) := by
  apply wrapperAt e.geometry (size os _) ⟨106,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨106,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 13) .LSL 0 from rfl]
  evaluateScalar inst424
  all_goals try rfl

def inst428 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+(-24)} else {s with pc := s.pc+4}

theorem at_inst428 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 428) :
    Path engine os.profile a.b [observe a.b.entry 107 s] s (inst428 s) := by
  apply wrapperAt e.geometry (size os _) ⟨107,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨107,by decide⟩ = .bCond .CC (-24) from rfl]
  evaluateScalar inst428
  all_goals try rfl

def inst432 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~(reg s 14)) true).2,pc := s.pc+4}

theorem at_inst432 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 432) :
    Path engine os.profile a.b [observe a.b.entry 108 s] s (inst432 s) := by
  apply wrapperAt e.geometry (size os _) ⟨108,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨108,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 14) .LSL 0 from rfl]
  evaluateScalar inst432
  all_goals try rfl

def inst436 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+(-32)} else {s with pc := s.pc+4}

theorem at_inst436 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 436) :
    Path engine os.profile a.b [observe a.b.entry 109 s] s (inst436 s) := by
  apply wrapperAt e.geometry (size os _) ⟨109,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨109,by decide⟩ = .bCond .HI (-32) from rfl]
  evaluateScalar inst436
  all_goals try rfl

def inst440 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 25 (reg s 25 ||| 0x1),pc := s.pc+4}

theorem at_inst440 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 440) :
    Path engine os.profile a.b [observe a.b.entry 110 s] s (inst440 s) := by
  apply wrapperAt e.geometry (size os _) ⟨110,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨110,by decide⟩ = .logicalImm .W64 .ORR (.gpr 25) (.gpr 25) 0x1 from rfl]
  evaluateScalar inst440
  all_goals try rfl

def inst444 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 12 (evalBitfield .W64 .UBFM (reg s 12) (reg s 9) 24 63),pc := s.pc+4}

theorem at_inst444 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 444) :
    Path engine os.profile a.b [observe a.b.entry 111 s] s (inst444 s) := by
  apply wrapperAt e.geometry (size os _) ⟨111,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨111,by decide⟩ = .bitfield .W64 .UBFM (.gpr 12) (.gpr 9) 24 63 from rfl]
  evaluateScalar inst444
  all_goals try rfl

def inst448 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 12 &&& 2).msb,z := (reg s 12 &&& 2) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst448 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 448) :
    Path engine os.profile a.b [observe a.b.entry 112 s] s (inst448 s) := by
  apply wrapperAt e.geometry (size os _) ⟨112,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨112,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 12) 2 from rfl]
  evaluateScalar inst448
  all_goals try rfl

def inst452 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+8} else {s with pc := s.pc+4}

theorem at_inst452 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 452) :
    Path engine os.profile a.b [observe a.b.entry 113 s] s (inst452 s) := by
  apply wrapperAt e.geometry (size os _) ⟨113,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨113,by decide⟩ = .bCond .EQ 8 from rfl]
  evaluateScalar inst452
  all_goals try rfl

def inst456 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 25 (reg s 25 ||| 0x2),pc := s.pc+4}

theorem at_inst456 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 456) :
    Path engine os.profile a.b [observe a.b.entry 114 s] s (inst456 s) := by
  apply wrapperAt e.geometry (size os _) ⟨114,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨114,by decide⟩ = .logicalImm .W64 .ORR (.gpr 25) (.gpr 25) 0x2 from rfl]
  evaluateScalar inst456
  all_goals try rfl

def inst460 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 13 (s.mem.read64 (reg s 21+8)),pc := s.pc+4}

theorem at_inst460 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 460)
    (access : s.mem.canRead (reg s 21+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 115 s] s (inst460 s) := by
  apply wrapperAt e.geometry (size os _) ⟨115,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨115,by decide⟩ = .ldr .W64 .X64 false (.gpr 13) (.Offset (.gpr 21) 8) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst460
  all_goals try rfl

def inst464 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~(reg s 13)) true).2,pc := s.pc+4}

theorem at_inst464 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 464) :
    Path engine os.profile a.b [observe a.b.entry 116 s] s (inst464 s) := by
  apply wrapperAt e.geometry (size os _) ⟨116,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨116,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 13) .LSL 0 from rfl]
  evaluateScalar inst464
  all_goals try rfl

def inst468 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+16} else {s with pc := s.pc+4}

theorem at_inst468 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 468) :
    Path engine os.profile a.b [observe a.b.entry 117 s] s (inst468 s) := by
  apply wrapperAt e.geometry (size os _) ⟨117,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨117,by decide⟩ = .bCond .NE 16 from rfl]
  evaluateScalar inst468
  all_goals try rfl

def inst472 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 25 (reg s 25 ||| 0x4),pc := s.pc+4}

theorem at_inst472 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 472) :
    Path engine os.profile a.b [observe a.b.entry 118 s] s (inst472 s) := by
  apply wrapperAt e.geometry (size os _) ⟨118,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨118,by decide⟩ = .logicalImm .W64 .ORR (.gpr 25) (.gpr 25) 0x4 from rfl]
  evaluateScalar inst472
  all_goals try rfl

def inst476 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 13 (s.mem.read64 (reg s 0+8)),pc := s.pc+4}

theorem at_inst476 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 476)
    (access : s.mem.canRead (reg s 0+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 119 s] s (inst476 s) := by
  apply wrapperAt e.geometry (size os _) ⟨119,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨119,by decide⟩ = .ldr .W64 .X64 false (.gpr 13) (.Offset (.gpr 0) 8) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst476
  all_goals try rfl

def inst480 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp) (reg s 13),pc := s.pc+4}

theorem at_inst480 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 480)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 120 s] s (inst480 s) := by
  apply wrapperAt e.geometry (size os _) ⟨120,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨120,by decide⟩ = .str .X64 (.gpr 13) (.Offset .sp 0) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst480
  all_goals try rfl

def inst484 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 9 &&& 67108864).msb,z := (reg s 9 &&& 67108864) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst484 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 484) :
    Path engine os.profile a.b [observe a.b.entry 121 s] s (inst484 s) := by
  apply wrapperAt e.geometry (size os _) ⟨121,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨121,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 9) 67108864 from rfl]
  evaluateScalar inst484
  all_goals try rfl

def inst488 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+12} else {s with pc := s.pc+4}

theorem at_inst488 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 488) :
    Path engine os.profile a.b [observe a.b.entry 122 s] s (inst488 s) := by
  apply wrapperAt e.geometry (size os _) ⟨122,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨122,by decide⟩ = .bCond .EQ 12 from rfl]
  evaluateScalar inst488
  all_goals try rfl

def inst492 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9 ||| 0x8000000),pc := s.pc+4}

theorem at_inst492 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 492) :
    Path engine os.profile a.b [observe a.b.entry 123 s] s (inst492 s) := by
  apply wrapperAt e.geometry (size os _) ⟨123,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨123,by decide⟩ = .logicalImm .W64 .ORR (.gpr 9) (.gpr 9) 0x8000000 from rfl]
  evaluateScalar inst492
  all_goals try rfl

def inst496 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 0+16) (reg s 9),pc := s.pc+4}

theorem at_inst496 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 496)
    (access : s.mem.canWrite (reg s 0+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 124 s] s (inst496 s) := by
  apply wrapperAt e.geometry (size os _) ⟨124,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨124,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 0) 16) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst496
  all_goals try rfl

def inst500 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 19-reg s 27),pc := s.pc+4}

theorem at_inst500 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 500) :
    Path engine os.profile a.b [observe a.b.entry 125 s] s (inst500 s) := by
  apply wrapperAt e.geometry (size os _) ⟨125,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨125,by decide⟩ = .addSubShift .W64 .SUB (.gpr 9) (.gpr 19) (.gpr 27) .LSL 0 from rfl]
  evaluateScalar inst500
  have diff (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
    rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64),BitVec.add_comm (~~~y) x,BitVec.add_assoc]
  rw [diff]
  all_goals try rfl

end Quic.OnAck.ARM64
