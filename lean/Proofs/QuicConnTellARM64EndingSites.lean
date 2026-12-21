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

def inst380 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+72)),pc := s.pc+4}

theorem at_inst380 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 380)
    (access : s.mem.canRead (reg s 19+72) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 95 s] s (inst380 s) := by
  apply wrapperAt e.geometry (size os _) ⟨95,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨95,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 72) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst380
  all_goals try rfl

def inst384 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 9 &&& 4).msb,z := (reg s 9 &&& 4) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst384 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 384) :
    Path engine os.profile a.b [observe a.b.entry 96 s] s (inst384 s) := by
  apply wrapperAt e.geometry (size os _) ⟨96,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨96,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 9) 4 from rfl]
  evaluateScalar inst384
  all_goals try rfl

def inst388 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+248} else {s with pc := s.pc+4}

theorem at_inst388 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 388) :
    Path engine os.profile a.b [observe a.b.entry 97 s] s (inst388 s) := by
  apply wrapperAt e.geometry (size os _) ⟨97,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨97,by decide⟩ = .bCond .EQ 248 from rfl]
  evaluateScalar inst388
  all_goals try rfl

def inst392 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 19+8)),pc := s.pc+4}

theorem at_inst392 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 392)
    (access : s.mem.canRead (reg s 19+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 98 s] s (inst392 s) := by
  apply wrapperAt e.geometry (size os _) ⟨98,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨98,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 19) 8) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst392
  all_goals try rfl

def inst396 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~(3#64)) true).2,pc := s.pc+4}

theorem at_inst396 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 396) :
    Path engine os.profile a.b [observe a.b.entry 99 s] s (inst396 s) := by
  apply wrapperAt e.geometry (size os _) ⟨99,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨99,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 10) 3 false from rfl]
  evaluateScalar inst396
  all_goals try rfl

def inst400 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+236} else {s with pc := s.pc+4}

theorem at_inst400 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 400) :
    Path engine os.profile a.b [observe a.b.entry 100 s] s (inst400 s) := by
  apply wrapperAt e.geometry (size os _) ⟨100,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨100,by decide⟩ = .bCond .CC 236 from rfl]
  evaluateScalar inst400
  all_goals try rfl

def inst404 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 9 &&& 1).msb,z := (reg s 9 &&& 1) == 0,c := false,v := false},pc := s.pc+4}

theorem at_inst404 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 404) :
    Path engine os.profile a.b [observe a.b.entry 101 s] s (inst404 s) := by
  apply wrapperAt e.geometry (size os _) ⟨101,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨101,by decide⟩ = .logicalImm .W64 .ANDS .xzr (.gpr 9) 1 from rfl]
  evaluateScalar inst404
  all_goals try rfl

def inst408 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+100} else {s with pc := s.pc+4}

theorem at_inst408 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 408) :
    Path engine os.profile a.b [observe a.b.entry 102 s] s (inst408 s) := by
  apply wrapperAt e.geometry (size os _) ⟨102,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨102,by decide⟩ = .bCond .NE 100 from rfl]
  evaluateScalar inst408
  all_goals try rfl

def inst412 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 19+16)),pc := s.pc+4}

theorem at_inst412 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 412)
    (access : s.mem.canRead (reg s 19+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 103 s] s (inst412 s) := by
  apply wrapperAt e.geometry (size os _) ⟨103,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨103,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 19) 16) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst412
  all_goals try rfl

def inst416 (s : Arm64.State) : Arm64.State :=
  if reg s 10 = 0 then {s with pc := s.pc+4} else {s with pc := s.pc+208}

theorem at_inst416 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 416) :
    Path engine os.profile a.b [observe a.b.entry 104 s] s (inst416 s) := by
  apply wrapperAt e.geometry (size os _) ⟨104,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨104,by decide⟩ = .cbz .W64 true (.gpr 10) 208 from rfl]
  evaluateScalar inst416
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

def inst420 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 28),pc := s.pc+4}

theorem at_inst420 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 420) :
    Path engine os.profile a.b [observe a.b.entry 105 s] s (inst420 s) := by
  apply wrapperAt e.geometry (size os _) ⟨105,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨105,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 28) .LSL 0 from rfl]
  evaluateScalar inst420
  all_goals try rfl

def inst424 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 21),pc := s.pc+4}

theorem at_inst424 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 424) :
    Path engine os.profile a.b [observe a.b.entry 106 s] s (inst424 s) := by
  apply wrapperAt e.geometry (size os _) ⟨106,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨106,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 21) .LSL 0 from rfl]
  evaluateScalar inst424
  all_goals try rfl

def inst428 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+96),pc := s.pc+4}

theorem at_inst428 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 428) :
    Path engine os.profile a.b [observe a.b.entry 107 s] s (inst428 s) := by
  apply wrapperAt e.geometry (size os _) ⟨107,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨107,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 96 false from rfl]
  evaluateScalar inst428
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst436 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+96)),pc := s.pc+4}

theorem at_inst436 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 436)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+96) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 109 s] s (inst436 s) := by
  apply wrapperAt e.geometry (size os _) ⟨109,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨109,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 96) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst436
  all_goals try rfl

def inst440 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 0) (~~~(48#64)) true).2,pc := s.pc+4}

theorem at_inst440 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 440) :
    Path engine os.profile a.b [observe a.b.entry 110 s] s (inst440 s) := by
  apply wrapperAt e.geometry (size os _) ⟨110,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨110,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 0) 48 false from rfl]
  evaluateScalar inst440
  all_goals try rfl

def inst444 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+192} else {s with pc := s.pc+4}

theorem at_inst444 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 444) :
    Path engine os.profile a.b [observe a.b.entry 111 s] s (inst444 s) := by
  apply wrapperAt e.geometry (size os _) ⟨111,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨111,by decide⟩ = .bCond .CC 192 from rfl]
  evaluateScalar inst444
  all_goals try rfl

end Quic.ConnTell.ARM64
