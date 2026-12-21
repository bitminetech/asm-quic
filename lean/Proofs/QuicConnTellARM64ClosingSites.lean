import Proofs.QuicConnTellARM64Epilogue

namespace Quic.ConnTell.ARM64

open Arm64
open Quic.Baseline Quic.ConnTell.Registered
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

def inst448 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 4,pc := s.pc+4}

theorem at_inst448 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 448) :
    Path engine os.profile a.b [observe a.b.entry 112 s] s (inst448 s) := by
  apply wrapperAt e.geometry (size os _) ⟨112,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨112,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 4 0 from rfl]
  evaluateScalar inst448
  all_goals try rfl

def inst452 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 48,pc := s.pc+4}

theorem at_inst452 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 452) :
    Path engine os.profile a.b [observe a.b.entry 113 s] s (inst452 s) := by
  apply wrapperAt e.geometry (size os _) ⟨113,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨113,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 1) 48 0 from rfl]
  evaluateScalar inst452
  all_goals try rfl

def inst456 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.sp+128),pc := s.pc+4}

theorem at_inst456 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 456) :
    Path engine os.profile a.b [observe a.b.entry 114 s] s (inst456 s) := by
  apply wrapperAt e.geometry (size os _) ⟨114,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨114,by decide⟩ = .addSubImm .W64 .ADD (.gpr 9) .sp 128 false from rfl]
  evaluateScalar inst456
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst460 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (reg s 9) (reg s 0)).write64 (reg s 9+8) (reg s 1),pc := s.pc+4}

theorem at_inst460 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 460)
    (h0 : s.mem.canWrite (reg s 9) 8 = true) (h1 : s.mem.canWrite (reg s 9+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 115 s] s (inst460 s) := by
  apply wrapperAt e.geometry (size os _) ⟨115,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨115,by decide⟩ = .stp .W64 (.gpr 0) (.gpr 1) (.Offset (.gpr 9) 0) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar inst460
  all_goals try rfl

def inst464 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 28),pc := s.pc+4}

theorem at_inst464 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 464) :
    Path engine os.profile a.b [observe a.b.entry 116 s] s (inst464 s) := by
  apply wrapperAt e.geometry (size os _) ⟨116,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨116,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 28) .LSL 0 from rfl]
  evaluateScalar inst464
  all_goals try rfl

def inst468 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 9),pc := s.pc+4}

theorem at_inst468 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 468) :
    Path engine os.profile a.b [observe a.b.entry 117 s] s (inst468 s) := by
  apply wrapperAt e.geometry (size os _) ⟨117,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨117,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 9) .LSL 0 from rfl]
  evaluateScalar inst468
  all_goals try rfl

def inst472 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 9+16),pc := s.pc+4}

theorem at_inst472 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 472) :
    Path engine os.profile a.b [observe a.b.entry 118 s] s (inst472 s) := by
  apply wrapperAt e.geometry (size os _) ⟨118,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨118,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 9) 16 false from rfl]
  evaluateScalar inst472
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst480 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+4} else {s with pc := s.pc+156}

theorem at_inst480 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 480) :
    Path engine os.profile a.b [observe a.b.entry 120 s] s (inst480 s) := by
  apply wrapperAt e.geometry (size os _) ⟨120,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨120,by decide⟩ = .cbz .W64 true (.gpr 0) 156 from rfl]
  evaluateScalar inst480
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

def inst484 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+144)),pc := s.pc+4}

theorem at_inst484 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 484)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+144) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 121 s] s (inst484 s) := by
  apply wrapperAt e.geometry (size os _) ⟨121,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨121,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 144) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst484
  all_goals try rfl

def inst488 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 28+reg s 0),pc := s.pc+4}

theorem at_inst488 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 488) :
    Path engine os.profile a.b [observe a.b.entry 122 s] s (inst488 s) := by
  apply wrapperAt e.geometry (size os _) ⟨122,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨122,by decide⟩ = .addSubShift .W64 .ADD (.gpr 0) (.gpr 28) (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst488
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst492 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 20 (reg s 0),pc := s.pc+4}

theorem at_inst492 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 492) :
    Path engine os.profile a.b [observe a.b.entry 123 s] s (inst492 s) := by
  apply wrapperAt e.geometry (size os _) ⟨123,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨123,by decide⟩ = .logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst492
  all_goals try rfl

def inst496 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+24)),pc := s.pc+4}

theorem at_inst496 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 496)
    (access : s.mem.canRead (reg s 19+24) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 124 s] s (inst496 s) := by
  apply wrapperAt e.geometry (size os _) ⟨124,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨124,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 24) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst496
  all_goals try rfl

def inst500 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 20+24) (reg s 9),pc := s.pc+4}

theorem at_inst500 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 500)
    (access : s.mem.canWrite (reg s 20+24) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 125 s] s (inst500 s) := by
  apply wrapperAt e.geometry (size os _) ⟨125,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨125,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 20) 24) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst500
  all_goals try rfl

def inst504 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+104}

theorem at_inst504 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 504) :
    Path engine os.profile a.b [observe a.b.entry 126 s] s (inst504 s) := by
  apply wrapperAt e.geometry (size os _) ⟨126,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨126,by decide⟩ = .b 104 from rfl]
  evaluateScalar inst504
  all_goals try rfl

def inst508 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 28),pc := s.pc+4}

theorem at_inst508 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 508) :
    Path engine os.profile a.b [observe a.b.entry 127 s] s (inst508 s) := by
  apply wrapperAt e.geometry (size os _) ⟨127,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨127,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 28) .LSL 0 from rfl]
  evaluateScalar inst508
  all_goals try rfl

def inst512 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 21),pc := s.pc+4}

theorem at_inst512 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 512) :
    Path engine os.profile a.b [observe a.b.entry 128 s] s (inst512 s) := by
  apply wrapperAt e.geometry (size os _) ⟨128,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨128,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 21) .LSL 0 from rfl]
  evaluateScalar inst512
  all_goals try rfl

def inst516 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+96),pc := s.pc+4}

theorem at_inst516 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 516) :
    Path engine os.profile a.b [observe a.b.entry 129 s] s (inst516 s) := by
  apply wrapperAt e.geometry (size os _) ⟨129,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨129,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 96 false from rfl]
  evaluateScalar inst516
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst524 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+96)),pc := s.pc+4}

theorem at_inst524 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 524)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+96) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 131 s] s (inst524 s) := by
  apply wrapperAt e.geometry (size os _) ⟨131,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨131,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 96) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst524
  all_goals try rfl

def inst528 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 0) (~~~(48#64)) true).2,pc := s.pc+4}

theorem at_inst528 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 528) :
    Path engine os.profile a.b [observe a.b.entry 132 s] s (inst528 s) := by
  apply wrapperAt e.geometry (size os _) ⟨132,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨132,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 0) 48 false from rfl]
  evaluateScalar inst528
  all_goals try rfl

def inst532 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+104} else {s with pc := s.pc+4}

theorem at_inst532 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 532) :
    Path engine os.profile a.b [observe a.b.entry 133 s] s (inst532 s) := by
  apply wrapperAt e.geometry (size os _) ⟨133,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨133,by decide⟩ = .bCond .CC 104 from rfl]
  evaluateScalar inst532
  all_goals try rfl

def inst536 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 5,pc := s.pc+4}

theorem at_inst536 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 536) :
    Path engine os.profile a.b [observe a.b.entry 134 s] s (inst536 s) := by
  apply wrapperAt e.geometry (size os _) ⟨134,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨134,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 5 0 from rfl]
  evaluateScalar inst536
  all_goals try rfl

def inst540 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 48,pc := s.pc+4}

theorem at_inst540 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 540) :
    Path engine os.profile a.b [observe a.b.entry 135 s] s (inst540 s) := by
  apply wrapperAt e.geometry (size os _) ⟨135,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨135,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 1) 48 0 from rfl]
  evaluateScalar inst540
  all_goals try rfl

def inst544 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.sp+128),pc := s.pc+4}

theorem at_inst544 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 544) :
    Path engine os.profile a.b [observe a.b.entry 136 s] s (inst544 s) := by
  apply wrapperAt e.geometry (size os _) ⟨136,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨136,by decide⟩ = .addSubImm .W64 .ADD (.gpr 9) .sp 128 false from rfl]
  evaluateScalar inst544
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst548 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (reg s 9) (reg s 0)).write64 (reg s 9+8) (reg s 1),pc := s.pc+4}

theorem at_inst548 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 548)
    (h0 : s.mem.canWrite (reg s 9) 8 = true) (h1 : s.mem.canWrite (reg s 9+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 137 s] s (inst548 s) := by
  apply wrapperAt e.geometry (size os _) ⟨137,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨137,by decide⟩ = .stp .W64 (.gpr 0) (.gpr 1) (.Offset (.gpr 9) 0) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar inst548
  all_goals try rfl

def inst552 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 28),pc := s.pc+4}

theorem at_inst552 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 552) :
    Path engine os.profile a.b [observe a.b.entry 138 s] s (inst552 s) := by
  apply wrapperAt e.geometry (size os _) ⟨138,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨138,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 28) .LSL 0 from rfl]
  evaluateScalar inst552
  all_goals try rfl

def inst556 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 9),pc := s.pc+4}

theorem at_inst556 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 556) :
    Path engine os.profile a.b [observe a.b.entry 139 s] s (inst556 s) := by
  apply wrapperAt e.geometry (size os _) ⟨139,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨139,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 9) .LSL 0 from rfl]
  evaluateScalar inst556
  all_goals try rfl

def inst560 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 9+16),pc := s.pc+4}

theorem at_inst560 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 560) :
    Path engine os.profile a.b [observe a.b.entry 140 s] s (inst560 s) := by
  apply wrapperAt e.geometry (size os _) ⟨140,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨140,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 9) 16 false from rfl]
  evaluateScalar inst560
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst568 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+4} else {s with pc := s.pc+68}

theorem at_inst568 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 568) :
    Path engine os.profile a.b [observe a.b.entry 142 s] s (inst568 s) := by
  apply wrapperAt e.geometry (size os _) ⟨142,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨142,by decide⟩ = .cbz .W64 true (.gpr 0) 68 from rfl]
  evaluateScalar inst568
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

def inst572 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+144)),pc := s.pc+4}

theorem at_inst572 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 572)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+144) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 143 s] s (inst572 s) := by
  apply wrapperAt e.geometry (size os _) ⟨143,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨143,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 144) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst572
  all_goals try rfl

def inst576 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 28+reg s 0),pc := s.pc+4}

theorem at_inst576 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 576) :
    Path engine os.profile a.b [observe a.b.entry 144 s] s (inst576 s) := by
  apply wrapperAt e.geometry (size os _) ⟨144,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨144,by decide⟩ = .addSubShift .W64 .ADD (.gpr 0) (.gpr 28) (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst576
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst580 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 20 (reg s 0),pc := s.pc+4}

theorem at_inst580 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 580) :
    Path engine os.profile a.b [observe a.b.entry 145 s] s (inst580 s) := by
  apply wrapperAt e.geometry (size os _) ⟨145,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨145,by decide⟩ = .logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst580
  all_goals try rfl

def inst584 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 27),pc := s.pc+4}

theorem at_inst584 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 584) :
    Path engine os.profile a.b [observe a.b.entry 146 s] s (inst584 s) := by
  apply wrapperAt e.geometry (size os _) ⟨146,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨146,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 27) .LSL 0 from rfl]
  evaluateScalar inst584
  all_goals try rfl

def inst588 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 19),pc := s.pc+4}

theorem at_inst588 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 588) :
    Path engine os.profile a.b [observe a.b.entry 147 s] s (inst588 s) := by
  apply wrapperAt e.geometry (size os _) ⟨147,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨147,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 19) .LSL 0 from rfl]
  evaluateScalar inst588
  all_goals try rfl

def inst592 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 20+16),pc := s.pc+4}

theorem at_inst592 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 592) :
    Path engine os.profile a.b [observe a.b.entry 148 s] s (inst592 s) := by
  apply wrapperAt e.geometry (size os _) ⟨148,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨148,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 20) 16 false from rfl]
  evaluateScalar inst592
  try rw [BitVec.add_comm]
  all_goals try rfl

end Quic.ConnTell.ARM64
