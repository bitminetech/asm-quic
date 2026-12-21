import Proofs.QuicFrameAckARM64SaveFrame

namespace Quic.FrameAck.ARM64

open Arm64
open Quic.Baseline Quic.FrameAck.Registered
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

def inst316 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 26 (1),pc := s.pc+4}

theorem at_inst316 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 316) :
    Path engine os.profile a.b [observe a.b.entry 79 s] s (inst316 s) := by
  apply wrapperAt e.geometry (size os _) ⟨79,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨79,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 26) 1 0 from rfl]
  evaluateScalar inst316
  all_goals try rfl

def inst320 (s : Arm64.State) : Arm64.State :=
  if reg s 24 = 0 then {s with pc := s.pc+176} else {s with pc := s.pc+4}

theorem at_inst320 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 320) :
    Path engine os.profile a.b [observe a.b.entry 80 s] s (inst320 s) := by
  apply wrapperAt e.geometry (size os _) ⟨80,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨80,by decide⟩ = .cbz .W64 false (.gpr 24) 176 from rfl]
  evaluateScalar inst320
  all_goals try rfl

def inst324 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 20),pc := s.pc+4}

theorem at_inst324 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 324) :
    Path engine os.profile a.b [observe a.b.entry 81 s] s (inst324 s) := by
  apply wrapperAt e.geometry (size os _) ⟨81,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨81,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0 from rfl]
  evaluateScalar inst324
  all_goals try rfl

def inst328 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 21),pc := s.pc+4}

theorem at_inst328 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 328) :
    Path engine os.profile a.b [observe a.b.entry 82 s] s (inst328 s) := by
  apply wrapperAt e.geometry (size os _) ⟨82,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨82,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 21) .LSL 0 from rfl]
  evaluateScalar inst328
  all_goals try rfl

def inst332 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 0) (~~~reg s 1) true).2,pc := s.pc+4}

theorem at_inst332 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 332) :
    Path engine os.profile a.b [observe a.b.entry 83 s] s (inst332 s) := by
  apply wrapperAt e.geometry (size os _) ⟨83,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨83,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 0) (.gpr 1) .LSL 0 from rfl]
  evaluateScalar inst332
  all_goals try rfl

def inst336 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+88} else {s with pc := s.pc+4}

theorem at_inst336 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 336) :
    Path engine os.profile a.b [observe a.b.entry 84 s] s (inst336 s) := by
  apply wrapperAt e.geometry (size os _) ⟨84,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨84,by decide⟩ = .bCond .CS 88 from rfl]
  evaluateScalar inst336
  all_goals try rfl

def inst340 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+144) (reg s 0),pc := s.pc+4}

theorem at_inst340 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 340)
    (al : s.spAligned = true)
    (lo : s.mem.canWrite (s.sp+144) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 85 s] s (inst340 s) := by
  apply wrapperAt e.geometry (size os _) ⟨85,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨85,by decide⟩ = .str .X64 (.gpr 0) (.Offset .sp 144) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo
  evaluateScalar inst340
  all_goals try rfl

def inst344 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 3 (reg s 1-reg s 0),pc := s.pc+4}

theorem at_inst344 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 344) :
    Path engine os.profile a.b [observe a.b.entry 86 s] s (inst344 s) := by
  apply wrapperAt e.geometry (size os _) ⟨86,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨86,by decide⟩ = .addSubShift .W64 .SUB (.gpr 3) (.gpr 1) (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst344
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def inst348 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 3) (~~~16#64) true).2,pc := s.pc+4}

theorem at_inst348 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 348) :
    Path engine os.profile a.b [observe a.b.entry 87 s] s (inst348 s) := by
  apply wrapperAt e.geometry (size os _) ⟨87,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨87,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 3) 16 false from rfl]
  evaluateScalar inst348
  all_goals try rfl

def inst352 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 4 (16),pc := s.pc+4}

theorem at_inst352 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 352) :
    Path engine os.profile a.b [observe a.b.entry 88 s] s (inst352 s) := by
  apply wrapperAt e.geometry (size os _) ⟨88,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨88,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 4) 16 0 from rfl]
  evaluateScalar inst352
  all_goals try rfl

def inst356 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 3 (if ConditionHolds .LS s.pstate then reg s 3 else reg s 4),pc := s.pc+4}

theorem at_inst356 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 356) :
    Path engine os.profile a.b [observe a.b.entry 89 s] s (inst356 s) := by
  apply wrapperAt e.geometry (size os _) ⟨89,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨89,by decide⟩ = .condSelect .W64 .CSEL (.gpr 3) (.gpr 3) (.gpr 4) .LS from rfl]
  evaluateScalar inst356
  all_goals try rfl

def inst360 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+112) (reg s 3),pc := s.pc+4}

theorem at_inst360 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 360)
    (al : s.spAligned = true)
    (lo : s.mem.canWrite (s.sp+112) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 90 s] s (inst360 s) := by
  apply wrapperAt e.geometry (size os _) ⟨90,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨90,by decide⟩ = .str .X64 (.gpr 3) (.Offset .sp 112) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo
  evaluateScalar inst360
  all_goals try rfl

def inst364 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 4 (s.sp+96#64),pc := s.pc+4}

theorem at_inst364 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 364) :
    Path engine os.profile a.b [observe a.b.entry 91 s] s (inst364 s) := by
  apply wrapperAt e.geometry (size os _) ⟨91,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨91,by decide⟩ = .addSubImm .W64 .ADD (.gpr 4) .sp 96 false from rfl]
  evaluateScalar inst364
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def inst368 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 5 (0),pc := s.pc+4}

theorem at_inst368 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 368) :
    Path engine os.profile a.b [observe a.b.entry 92 s] s (inst368 s) := by
  apply wrapperAt e.geometry (size os _) ⟨92,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨92,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 5) 0 0 from rfl]
  evaluateScalar inst368
  all_goals try rfl

def inst372 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 6 ((s.mem.read8 (reg s 0+reg s 5)).setWidth 64),pc := s.pc+4}

theorem at_inst372 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 372)
    (lo : s.mem.canRead (reg s 0+reg s 5) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 93 s] s (inst372 s) := by
  apply wrapperAt e.geometry (size os _) ⟨93,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨93,by decide⟩ = .ldr .W32 .B8 false (.gpr 6) (.RegOffset (.gpr 0) (.gpr 5) .UXTX 0) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo
  evaluateScalar inst372
  all_goals try rfl

def inst376 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write8 (reg s 4+reg s 5) ((reg s 6).setWidth 8),pc := s.pc+4}

theorem at_inst376 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 376)
    (lo : s.mem.canWrite (reg s 4+reg s 5) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 94 s] s (inst376 s) := by
  apply wrapperAt e.geometry (size os _) ⟨94,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨94,by decide⟩ = .str .B8 (.gpr 6) (.RegOffset (.gpr 4) (.gpr 5) .UXTX 0) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo
  evaluateScalar inst376
  all_goals try rfl

def inst380 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 5 (reg s 5+1#64),pc := s.pc+4}

theorem at_inst380 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 380) :
    Path engine os.profile a.b [observe a.b.entry 95 s] s (inst380 s) := by
  apply wrapperAt e.geometry (size os _) ⟨95,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨95,by decide⟩ = .addSubImm .W64 .ADD (.gpr 5) (.gpr 5) 1 false from rfl]
  evaluateScalar inst380
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def inst384 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 5) (~~~reg s 3) true).2,pc := s.pc+4}

theorem at_inst384 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 384) :
    Path engine os.profile a.b [observe a.b.entry 96 s] s (inst384 s) := by
  apply wrapperAt e.geometry (size os _) ⟨96,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨96,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 3) .LSL 0 from rfl]
  evaluateScalar inst384
  all_goals try rfl

def inst388 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+(-16)} else {s with pc := s.pc+4}

theorem at_inst388 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 388) :
    Path engine os.profile a.b [observe a.b.entry 97 s] s (inst388 s) := by
  apply wrapperAt e.geometry (size os _) ⟨97,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨97,by decide⟩ = .bCond .CC (-16) from rfl]
  evaluateScalar inst388
  all_goals try rfl

def inst392 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 4),pc := s.pc+4}

theorem at_inst392 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 392) :
    Path engine os.profile a.b [observe a.b.entry 98 s] s (inst392 s) := by
  apply wrapperAt e.geometry (size os _) ⟨98,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨98,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 4) .LSL 0 from rfl]
  evaluateScalar inst392
  all_goals try rfl

def inst396 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 4+16#64),pc := s.pc+4}

theorem at_inst396 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 396) :
    Path engine os.profile a.b [observe a.b.entry 99 s] s (inst396 s) := by
  apply wrapperAt e.geometry (size os _) ⟨99,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨99,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) (.gpr 4) 16 false from rfl]
  evaluateScalar inst396
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def inst400 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 4+24#64),pc := s.pc+4}

theorem at_inst400 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 400) :
    Path engine os.profile a.b [observe a.b.entry 100 s] s (inst400 s) := by
  apply wrapperAt e.geometry (size os _) ⟨100,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨100,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 4) 24 false from rfl]
  evaluateScalar inst400
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def inst408 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+4} else {s with pc := s.pc+16}

theorem at_inst408 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 408) :
    Path engine os.profile a.b [observe a.b.entry 102 s] s (inst408 s) := by
  apply wrapperAt e.geometry (size os _) ⟨102,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨102,by decide⟩ = .cbz .W64 true (.gpr 0) 16 from rfl]
  evaluateScalar inst408
  all_goals try rfl

def inst412 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 0 (s.mem.read64 (s.sp+136))).write 2 (s.mem.read64 (s.sp+136+8)),pc := s.pc+4}

theorem at_inst412 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 412)
    (al : s.spAligned = true)
    (lo : s.mem.canRead (s.sp+136) 8 = true) (hi : s.mem.canRead (s.sp+136+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 103 s] s (inst412 s) := by
  apply wrapperAt e.geometry (size os _) ⟨103,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨103,by decide⟩ = .ldp .W64 false (.gpr 0) (.gpr 2) (.Offset .sp 136) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo hi
  evaluateScalar inst412
  all_goals try rfl

def inst416 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 0+reg s 2),pc := s.pc+4}

theorem at_inst416 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 416) :
    Path engine os.profile a.b [observe a.b.entry 104 s] s (inst416 s) := by
  apply wrapperAt e.geometry (size os _) ⟨104,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨104,by decide⟩ = .addSubShift .W64 .ADD (.gpr 0) (.gpr 0) (.gpr 2) .LSL 0 from rfl]
  evaluateScalar inst416
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def inst420 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+8}

theorem at_inst420 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 420) :
    Path engine os.profile a.b [observe a.b.entry 105 s] s (inst420 s) := by
  apply wrapperAt e.geometry (size os _) ⟨105,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨105,by decide⟩ = .b 8 from rfl]
  evaluateScalar inst420
  all_goals try rfl

def inst424 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (0),pc := s.pc+4}

theorem at_inst424 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 424) :
    Path engine os.profile a.b [observe a.b.entry 106 s] s (inst424 s) := by
  apply wrapperAt e.geometry (size os _) ⟨106,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨106,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 0 0 from rfl]
  evaluateScalar inst424
  all_goals try rfl

def inst428 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+188} else {s with pc := s.pc+4}

theorem at_inst428 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 428) :
    Path engine os.profile a.b [observe a.b.entry 107 s] s (inst428 s) := by
  apply wrapperAt e.geometry (size os _) ⟨107,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨107,by decide⟩ = .cbz .W64 false (.gpr 0) 188 from rfl]
  evaluateScalar inst428
  all_goals try rfl

def inst432 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 20 (reg s 0),pc := s.pc+4}

theorem at_inst432 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 432) :
    Path engine os.profile a.b [observe a.b.entry 108 s] s (inst432 s) := by
  apply wrapperAt e.geometry (size os _) ⟨108,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨108,by decide⟩ = .logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst432
  all_goals try rfl

def inst436 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 9 (s.mem.read64 (s.sp+120))).write 10 (s.mem.read64 (s.sp+120+8)),pc := s.pc+4}

theorem at_inst436 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 436)
    (al : s.spAligned = true)
    (lo : s.mem.canRead (s.sp+120) 8 = true) (hi : s.mem.canRead (s.sp+120+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 109 s] s (inst436 s) := by
  apply wrapperAt e.geometry (size os _) ⟨109,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨109,by decide⟩ = .ldp .W64 false (.gpr 9) (.gpr 10) (.Offset .sp 120) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo hi
  evaluateScalar inst436
  all_goals try rfl

def inst440 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 11 (reg s 9+2#64),pc := s.pc+4}

theorem at_inst440 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 440) :
    Path engine os.profile a.b [observe a.b.entry 110 s] s (inst440 s) := by
  apply wrapperAt e.geometry (size os _) ⟨110,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨110,by decide⟩ = .addSubImm .W64 .ADD (.gpr 11) (.gpr 9) 2 false from rfl]
  evaluateScalar inst440
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def inst444 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 11) (~~~reg s 25) true).2,pc := s.pc+4}

theorem at_inst444 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 444) :
    Path engine os.profile a.b [observe a.b.entry 111 s] s (inst444 s) := by
  apply wrapperAt e.geometry (size os _) ⟨111,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨111,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 25) .LSL 0 from rfl]
  evaluateScalar inst444
  all_goals try rfl

def inst448 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+144} else {s with pc := s.pc+4}

theorem at_inst448 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 448) :
    Path engine os.profile a.b [observe a.b.entry 112 s] s (inst448 s) := by
  apply wrapperAt e.geometry (size os _) ⟨112,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨112,by decide⟩ = .bCond .HI 144 from rfl]
  evaluateScalar inst448
  all_goals try rfl

def inst452 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 12 (reg s 25-reg s 11),pc := s.pc+4}

theorem at_inst452 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 452) :
    Path engine os.profile a.b [observe a.b.entry 113 s] s (inst452 s) := by
  apply wrapperAt e.geometry (size os _) ⟨113,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨113,by decide⟩ = .addSubShift .W64 .SUB (.gpr 12) (.gpr 25) (.gpr 11) .LSL 0 from rfl]
  evaluateScalar inst452
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def inst456 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~reg s 12) true).2,pc := s.pc+4}

theorem at_inst456 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 456) :
    Path engine os.profile a.b [observe a.b.entry 114 s] s (inst456 s) := by
  apply wrapperAt e.geometry (size os _) ⟨114,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨114,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 12) .LSL 0 from rfl]
  evaluateScalar inst456
  all_goals try rfl

def inst460 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+132} else {s with pc := s.pc+4}

theorem at_inst460 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 460) :
    Path engine os.profile a.b [observe a.b.entry 115 s] s (inst460 s) := by
  apply wrapperAt e.geometry (size os _) ⟨115,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨115,by decide⟩ = .bCond .HI 132 from rfl]
  evaluateScalar inst460
  all_goals try rfl

def inst464 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 25 (reg s 12-reg s 10),pc := s.pc+4}

theorem at_inst464 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 464) :
    Path engine os.profile a.b [observe a.b.entry 116 s] s (inst464 s) := by
  apply wrapperAt e.geometry (size os _) ⟨116,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨116,by decide⟩ = .addSubShift .W64 .SUB (.gpr 25) (.gpr 12) (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst464
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def inst468 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 26) (~~~763#64) true).2,pc := s.pc+4}

theorem at_inst468 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 468) :
    Path engine os.profile a.b [observe a.b.entry 117 s] s (inst468 s) := by
  apply wrapperAt e.geometry (size os _) ⟨117,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨117,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 26) 763 false from rfl]
  evaluateScalar inst468
  all_goals try rfl

def inst472 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+120} else {s with pc := s.pc+4}

theorem at_inst472 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 472) :
    Path engine os.profile a.b [observe a.b.entry 118 s] s (inst472 s) := by
  apply wrapperAt e.geometry (size os _) ⟨118,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨118,by decide⟩ = .bCond .CS 120 from rfl]
  evaluateScalar inst472
  all_goals try rfl

def inst476 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 13 (reg s 23+(reg s 26 <<< 4)),pc := s.pc+4}

theorem at_inst476 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 476) :
    Path engine os.profile a.b [observe a.b.entry 119 s] s (inst476 s) := by
  apply wrapperAt e.geometry (size os _) ⟨119,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨119,by decide⟩ = .addSubShift .W64 .ADD (.gpr 13) (.gpr 23) (.gpr 26) .LSL 4 from rfl]
  evaluateScalar inst476
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def inst480 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (reg s 13) (reg s 25)).write64 (reg s 13+0+8) (reg s 12),pc := s.pc+4}

theorem at_inst480 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 480)
    (lo : s.mem.canWrite (reg s 13) 8 = true) (hi : s.mem.canWrite (reg s 13+0+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 120 s] s (inst480 s) := by
  apply wrapperAt e.geometry (size os _) ⟨120,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨120,by decide⟩ = .stp .W64 (.gpr 25) (.gpr 12) (.Offset (.gpr 13) 0) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo hi
  evaluateScalar inst480
  all_goals try rfl

def inst484 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 26 (reg s 26+1#64),pc := s.pc+4}

theorem at_inst484 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 484) :
    Path engine os.profile a.b [observe a.b.entry 121 s] s (inst484 s) := by
  apply wrapperAt e.geometry (size os _) ⟨121,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨121,by decide⟩ = .addSubImm .W64 .ADD (.gpr 26) (.gpr 26) 1 false from rfl]
  evaluateScalar inst484
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def inst488 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 24 (reg s 24-1),pc := s.pc+4}

theorem at_inst488 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 488) :
    Path engine os.profile a.b [observe a.b.entry 122 s] s (inst488 s) := by
  apply wrapperAt e.geometry (size os _) ⟨122,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨122,by decide⟩ = .addSubImm .W64 .SUB (.gpr 24) (.gpr 24) 1 false from rfl]
  evaluateScalar inst488
  apply congrArg (s.regs.write (24#5))
  bv_omega

def inst492 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+(-172)}

theorem at_inst492 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 492) :
    Path engine os.profile a.b [observe a.b.entry 123 s] s (inst492 s) := by
  apply wrapperAt e.geometry (size os _) ⟨123,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨123,by decide⟩ = .b (-172) from rfl]
  evaluateScalar inst492
  all_goals try rfl

def inst496 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 28+96)),pc := s.pc+4}

theorem at_inst496 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 496)
    (lo : s.mem.canRead (reg s 28+96) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 124 s] s (inst496 s) := by
  apply wrapperAt e.geometry (size os _) ⟨124,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨124,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 28) 96) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo
  evaluateScalar inst496
  all_goals try rfl

end Quic.FrameAck.ARM64
