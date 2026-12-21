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

def inst220 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 13 0,pc := s.pc+4}

theorem at_inst220 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 220) :
    Path engine os.profile a.b [observe a.b.entry 55 s] s (inst220 s) := by
  apply wrapperAt e.geometry (size os _) ⟨55,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨55,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 13) 0 0 from rfl]
  evaluateScalar inst220
  all_goals try rfl

def inst224 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 13) (~~~(reg s 22)) true).2,pc := s.pc+4}

theorem at_inst224 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 224) :
    Path engine os.profile a.b [observe a.b.entry 56 s] s (inst224 s) := by
  apply wrapperAt e.geometry (size os _) ⟨56,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨56,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 13) (.gpr 22) .LSL 0 from rfl]
  evaluateScalar inst224
  all_goals try rfl

def inst228 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+80} else {s with pc := s.pc+4}

theorem at_inst228 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 228) :
    Path engine os.profile a.b [observe a.b.entry 57 s] s (inst228 s) := by
  apply wrapperAt e.geometry (size os _) ⟨57,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨57,by decide⟩ = .bCond .CS 80 from rfl]
  evaluateScalar inst228
  all_goals try rfl

def inst232 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 14 (reg s 21+(reg s 13 <<< 4)),pc := s.pc+4}

theorem at_inst232 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 232) :
    Path engine os.profile a.b [observe a.b.entry 58 s] s (inst232 s) := by
  apply wrapperAt e.geometry (size os _) ⟨58,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨58,by decide⟩ = .addSubShift .W64 .ADD (.gpr 14) (.gpr 21) (.gpr 13) .LSL 4 from rfl]
  evaluateScalar inst232
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst236 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 15 (s.mem.read64 (reg s 14))).write 16 (s.mem.read64 (reg s 14+0+8)),pc := s.pc+4}

theorem at_inst236 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 236)
    (lo : s.mem.canRead (reg s 14) 8 = true) (hi : s.mem.canRead (reg s 14+0+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 59 s] s (inst236 s) := by
  apply wrapperAt e.geometry (size os _) ⟨59,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨59,by decide⟩ = .ldp .W64 false (.gpr 15) (.gpr 16) (.Offset (.gpr 14) 0) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo hi
  evaluateScalar inst236
  all_goals try rfl

def inst240 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 13 (reg s 13+1),pc := s.pc+4}

theorem at_inst240 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 240) :
    Path engine os.profile a.b [observe a.b.entry 60 s] s (inst240 s) := by
  apply wrapperAt e.geometry (size os _) ⟨60,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨60,by decide⟩ = .addSubImm .W64 .ADD (.gpr 13) (.gpr 13) 1 false from rfl]
  evaluateScalar inst240
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst244 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 12) (~~~(reg s 15)) true).2,pc := s.pc+4}

theorem at_inst244 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 244) :
    Path engine os.profile a.b [observe a.b.entry 61 s] s (inst244 s) := by
  apply wrapperAt e.geometry (size os _) ⟨61,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨61,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 15) .LSL 0 from rfl]
  evaluateScalar inst244
  all_goals try rfl

def inst248 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+(-24)} else {s with pc := s.pc+4}

theorem at_inst248 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 248) :
    Path engine os.profile a.b [observe a.b.entry 62 s] s (inst248 s) := by
  apply wrapperAt e.geometry (size os _) ⟨62,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨62,by decide⟩ = .bCond .CC (-24) from rfl]
  evaluateScalar inst248
  all_goals try rfl

def inst252 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 12) (~~~(reg s 16)) true).2,pc := s.pc+4}

theorem at_inst252 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 252) :
    Path engine os.profile a.b [observe a.b.entry 63 s] s (inst252 s) := by
  apply wrapperAt e.geometry (size os _) ⟨63,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨63,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 16) .LSL 0 from rfl]
  evaluateScalar inst252
  all_goals try rfl

def inst256 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+(-32)} else {s with pc := s.pc+4}

theorem at_inst256 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 256) :
    Path engine os.profile a.b [observe a.b.entry 64 s] s (inst256 s) := by
  apply wrapperAt e.geometry (size os _) ⟨64,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨64,by decide⟩ = .bCond .HI (-32) from rfl]
  evaluateScalar inst256
  all_goals try rfl

def inst260 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 13 (reg s 11 &&& 0xc),pc := s.pc+4}

theorem at_inst260 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 260) :
    Path engine os.profile a.b [observe a.b.entry 65 s] s (inst260 s) := by
  apply wrapperAt e.geometry (size os _) ⟨65,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨65,by decide⟩ = .logicalImm .W64 .AND (.gpr 13) (.gpr 11) 0xc from rfl]
  evaluateScalar inst260
  all_goals try rfl

def inst264 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 13) (~~~(8#64)) true).2,pc := s.pc+4}

theorem at_inst264 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 264) :
    Path engine os.profile a.b [observe a.b.entry 66 s] s (inst264 s) := by
  apply wrapperAt e.geometry (size os _) ⟨66,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨66,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 13) 8 false from rfl]
  evaluateScalar inst264
  all_goals try rfl

def inst268 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+32} else {s with pc := s.pc+4}

theorem at_inst268 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 268) :
    Path engine os.profile a.b [observe a.b.entry 67 s] s (inst268 s) := by
  apply wrapperAt e.geometry (size os _) ⟨67,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨67,by decide⟩ = .bCond .NE 32 from rfl]
  evaluateScalar inst268
  all_goals try rfl

def inst272 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 25 (reg s 25 ||| 0x1),pc := s.pc+4}

theorem at_inst272 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 272) :
    Path engine os.profile a.b [observe a.b.entry 68 s] s (inst272 s) := by
  apply wrapperAt e.geometry (size os _) ⟨68,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨68,by decide⟩ = .logicalImm .W64 .ORR (.gpr 25) (.gpr 25) 0x1 from rfl]
  evaluateScalar inst272
  all_goals try rfl

def inst276 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 13 (s.mem.read64 (reg s 21+8)),pc := s.pc+4}

theorem at_inst276 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 276)
    (access : s.mem.canRead (reg s 21+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 69 s] s (inst276 s) := by
  apply wrapperAt e.geometry (size os _) ⟨69,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨69,by decide⟩ = .ldr .W64 .X64 false (.gpr 13) (.Offset (.gpr 21) 8) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst276
  all_goals try rfl

def inst280 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 12) (~~~(reg s 13)) true).2,pc := s.pc+4}

theorem at_inst280 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 280) :
    Path engine os.profile a.b [observe a.b.entry 70 s] s (inst280 s) := by
  apply wrapperAt e.geometry (size os _) ⟨70,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨70,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 13) .LSL 0 from rfl]
  evaluateScalar inst280
  all_goals try rfl

def inst284 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+16} else {s with pc := s.pc+4}

theorem at_inst284 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 284) :
    Path engine os.profile a.b [observe a.b.entry 71 s] s (inst284 s) := by
  apply wrapperAt e.geometry (size os _) ⟨71,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨71,by decide⟩ = .bCond .NE 16 from rfl]
  evaluateScalar inst284
  all_goals try rfl

def inst288 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 25 (reg s 25 ||| 0x4),pc := s.pc+4}

theorem at_inst288 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 288) :
    Path engine os.profile a.b [observe a.b.entry 72 s] s (inst288 s) := by
  apply wrapperAt e.geometry (size os _) ⟨72,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨72,by decide⟩ = .logicalImm .W64 .ORR (.gpr 25) (.gpr 25) 0x4 from rfl]
  evaluateScalar inst288
  all_goals try rfl

def inst292 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 13 (s.mem.read64 (reg s 9+8)),pc := s.pc+4}

theorem at_inst292 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 292)
    (access : s.mem.canRead (reg s 9+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 73 s] s (inst292 s) := by
  apply wrapperAt e.geometry (size os _) ⟨73,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨73,by decide⟩ = .ldr .W64 .X64 false (.gpr 13) (.Offset (.gpr 9) 8) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst292
  all_goals try rfl

def inst296 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp) (reg s 13),pc := s.pc+4}

theorem at_inst296 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 296)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 74 s] s (inst296 s) := by
  apply wrapperAt e.geometry (size os _) ⟨74,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨74,by decide⟩ = .str .X64 (.gpr 13) (.Offset .sp 0) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst296
  all_goals try rfl

def inst300 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 11 (reg s 11 ||| 0x4),pc := s.pc+4}

theorem at_inst300 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 300) :
    Path engine os.profile a.b [observe a.b.entry 75 s] s (inst300 s) := by
  apply wrapperAt e.geometry (size os _) ⟨75,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨75,by decide⟩ = .logicalImm .W64 .ORR (.gpr 11) (.gpr 11) 0x4 from rfl]
  evaluateScalar inst300
  all_goals try rfl

def inst304 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 9+16) (reg s 11),pc := s.pc+4}

theorem at_inst304 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 304)
    (access : s.mem.canWrite (reg s 9+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 76 s] s (inst304 s) := by
  apply wrapperAt e.geometry (size os _) ⟨76,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨76,by decide⟩ = .str .X64 (.gpr 11) (.Offset (.gpr 9) 16) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at access
  evaluateScalar inst304
  all_goals try rfl

def inst308 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9+24),pc := s.pc+4}

theorem at_inst308 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 308) :
    Path engine os.profile a.b [observe a.b.entry 77 s] s (inst308 s) := by
  apply wrapperAt e.geometry (size os _) ⟨77,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨77,by decide⟩ = .addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 24 false from rfl]
  evaluateScalar inst308
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst312 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (reg s 10-1),pc := s.pc+4}

theorem at_inst312 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 312) :
    Path engine os.profile a.b [observe a.b.entry 78 s] s (inst312 s) := by
  apply wrapperAt e.geometry (size os _) ⟨78,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨78,by decide⟩ = .addSubImm .W64 .SUB (.gpr 10) (.gpr 10) 1 false from rfl]
  evaluateScalar inst312
  apply congrArg (s.regs.write (10#5))
  bv_omega


def inst316 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+(-120)}

theorem at_inst316 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 316) :
    Path engine os.profile a.b [observe a.b.entry 79 s] s (inst316 s) := by
  apply wrapperAt e.geometry (size os _) ⟨79,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨79,by decide⟩ = .b (-120) from rfl]
  evaluateScalar inst316
  all_goals try rfl

def inst320 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 24 0,pc := s.pc+4}

theorem at_inst320 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 320) :
    Path engine os.profile a.b [observe a.b.entry 80 s] s (inst320 s) := by
  apply wrapperAt e.geometry (size os _) ⟨80,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨80,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 24) 0 0 from rfl]
  evaluateScalar inst320
  all_goals try rfl

end Quic.OnAck.ARM64
