import Proofs.QuicStreamOutARM64Moving

namespace Quic.StreamOut.ARM64

open Arm64
open Quic.Baseline Quic.StreamOut.Registered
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

def inst216 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 9 (reg s 9+1)).write 11 ((s.mem.read8 (reg s 9)).setWidth 64),pc := s.pc+4}

theorem at_inst216 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 216)
    (access : s.mem.canRead (reg s 9) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 54 s] s (inst216 s) := by
  apply wrapperAt e.geometry (size os _) ⟨54,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨54,by decide⟩ = .ldr .W32 .B8 false (.gpr 11) (.PostIndex (.gpr 9) 1) from rfl]
  change s.mem.canRead (s.regs.read 9#5) 1 = true at access
  evaluateScalar inst216
  all_goals try rfl

def inst220 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 21+1),mem := s.mem.write8 (reg s 21) ((reg s 11).setWidth 8),pc := s.pc+4}

theorem at_inst220 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 220)
    (access : s.mem.canWrite (reg s 21) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 55 s] s (inst220 s) := by
  apply wrapperAt e.geometry (size os _) ⟨55,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨55,by decide⟩ = .str .B8 (.gpr 11) (.PostIndex (.gpr 21) 1) from rfl]
  change s.mem.canWrite (s.regs.read 21#5) 1 = true at access
  evaluateScalar inst220
  all_goals try rfl

def inst224 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (AddWithCarry64 (reg s 10) (~~~1#64) true).1, pstate := (AddWithCarry64 (reg s 10) (~~~1#64) true).2, pc := s.pc+4}

theorem at_inst224 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 224) :
    Path engine os.profile a.b [observe a.b.entry 56 s] s (inst224 s) := by
  apply wrapperAt e.geometry (size os _) ⟨56,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨56,by decide⟩ = .addSubImm .W64 .SUBS (.gpr 10) (.gpr 10) 1 false from rfl]
  evaluateScalar inst224
  all_goals try rfl

def inst228 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-12)} else {s with pc := s.pc+4}

theorem at_inst228 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 228) :
    Path engine os.profile a.b [observe a.b.entry 57 s] s (inst228 s) := by
  apply wrapperAt e.geometry (size os _) ⟨57,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨57,by decide⟩ = .bCond .NE (-12) from rfl]
  evaluateScalar inst228
  all_goals try rfl

def inst264 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 9 (reg s 9+1)).write 11 ((s.mem.read8 (reg s 9)).setWidth 64),pc := s.pc+4}

theorem at_inst264 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 264)
    (access : s.mem.canRead (reg s 9) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 66 s] s (inst264 s) := by
  apply wrapperAt e.geometry (size os _) ⟨66,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨66,by decide⟩ = .ldr .W32 .B8 false (.gpr 11) (.PostIndex (.gpr 9) 1) from rfl]
  change s.mem.canRead (s.regs.read 9#5) 1 = true at access
  evaluateScalar inst264
  all_goals try rfl

def inst268 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 21+1),mem := s.mem.write8 (reg s 21) ((reg s 11).setWidth 8),pc := s.pc+4}

theorem at_inst268 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 268)
    (access : s.mem.canWrite (reg s 21) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 67 s] s (inst268 s) := by
  apply wrapperAt e.geometry (size os _) ⟨67,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨67,by decide⟩ = .str .B8 (.gpr 11) (.PostIndex (.gpr 21) 1) from rfl]
  change s.mem.canWrite (s.regs.read 21#5) 1 = true at access
  evaluateScalar inst268
  all_goals try rfl

def inst272 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (AddWithCarry64 (reg s 10) (~~~1#64) true).1, pstate := (AddWithCarry64 (reg s 10) (~~~1#64) true).2, pc := s.pc+4}

theorem at_inst272 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 272) :
    Path engine os.profile a.b [observe a.b.entry 68 s] s (inst272 s) := by
  apply wrapperAt e.geometry (size os _) ⟨68,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨68,by decide⟩ = .addSubImm .W64 .SUBS (.gpr 10) (.gpr 10) 1 false from rfl]
  evaluateScalar inst272
  all_goals try rfl

def inst276 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-12)} else {s with pc := s.pc+4}

theorem at_inst276 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 276) :
    Path engine os.profile a.b [observe a.b.entry 69 s] s (inst276 s) := by
  apply wrapperAt e.geometry (size os _) ⟨69,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨69,by decide⟩ = .bCond .NE (-12) from rfl]
  evaluateScalar inst276
  all_goals try rfl

def inst312 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 9 (reg s 9+1)).write 11 ((s.mem.read8 (reg s 9)).setWidth 64),pc := s.pc+4}

theorem at_inst312 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 312)
    (access : s.mem.canRead (reg s 9) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 78 s] s (inst312 s) := by
  apply wrapperAt e.geometry (size os _) ⟨78,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨78,by decide⟩ = .ldr .W32 .B8 false (.gpr 11) (.PostIndex (.gpr 9) 1) from rfl]
  change s.mem.canRead (s.regs.read 9#5) 1 = true at access
  evaluateScalar inst312
  all_goals try rfl

def inst316 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 21+1),mem := s.mem.write8 (reg s 21) ((reg s 11).setWidth 8),pc := s.pc+4}

theorem at_inst316 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 316)
    (access : s.mem.canWrite (reg s 21) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 79 s] s (inst316 s) := by
  apply wrapperAt e.geometry (size os _) ⟨79,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨79,by decide⟩ = .str .B8 (.gpr 11) (.PostIndex (.gpr 21) 1) from rfl]
  change s.mem.canWrite (s.regs.read 21#5) 1 = true at access
  evaluateScalar inst316
  all_goals try rfl

def inst320 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (AddWithCarry64 (reg s 10) (~~~1#64) true).1, pstate := (AddWithCarry64 (reg s 10) (~~~1#64) true).2, pc := s.pc+4}

theorem at_inst320 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 320) :
    Path engine os.profile a.b [observe a.b.entry 80 s] s (inst320 s) := by
  apply wrapperAt e.geometry (size os _) ⟨80,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨80,by decide⟩ = .addSubImm .W64 .SUBS (.gpr 10) (.gpr 10) 1 false from rfl]
  evaluateScalar inst320
  all_goals try rfl

def inst324 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-12)} else {s with pc := s.pc+4}

theorem at_inst324 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 324) :
    Path engine os.profile a.b [observe a.b.entry 81 s] s (inst324 s) := by
  apply wrapperAt e.geometry (size os _) ⟨81,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨81,by decide⟩ = .bCond .NE (-12) from rfl]
  evaluateScalar inst324
  all_goals try rfl

def inst480 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 9 (reg s 9+1)).write 11 ((s.mem.read8 (reg s 9)).setWidth 64),pc := s.pc+4}

theorem at_inst480 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 480)
    (access : s.mem.canRead (reg s 9) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 120 s] s (inst480 s) := by
  apply wrapperAt e.geometry (size os _) ⟨120,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨120,by decide⟩ = .ldr .W32 .B8 false (.gpr 11) (.PostIndex (.gpr 9) 1) from rfl]
  change s.mem.canRead (s.regs.read 9#5) 1 = true at access
  evaluateScalar inst480
  all_goals try rfl

def inst484 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 21+1),mem := s.mem.write8 (reg s 21) ((reg s 11).setWidth 8),pc := s.pc+4}

theorem at_inst484 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 484)
    (access : s.mem.canWrite (reg s 21) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 121 s] s (inst484 s) := by
  apply wrapperAt e.geometry (size os _) ⟨121,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨121,by decide⟩ = .str .B8 (.gpr 11) (.PostIndex (.gpr 21) 1) from rfl]
  change s.mem.canWrite (s.regs.read 21#5) 1 = true at access
  evaluateScalar inst484
  all_goals try rfl

def inst488 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (AddWithCarry64 (reg s 10) (~~~1#64) true).1, pstate := (AddWithCarry64 (reg s 10) (~~~1#64) true).2, pc := s.pc+4}

theorem at_inst488 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 488) :
    Path engine os.profile a.b [observe a.b.entry 122 s] s (inst488 s) := by
  apply wrapperAt e.geometry (size os _) ⟨122,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨122,by decide⟩ = .addSubImm .W64 .SUBS (.gpr 10) (.gpr 10) 1 false from rfl]
  evaluateScalar inst488
  all_goals try rfl

def inst492 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-12)} else {s with pc := s.pc+4}

theorem at_inst492 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 492) :
    Path engine os.profile a.b [observe a.b.entry 123 s] s (inst492 s) := by
  apply wrapperAt e.geometry (size os _) ⟨123,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨123,by decide⟩ = .bCond .NE (-12) from rfl]
  evaluateScalar inst492
  all_goals try rfl

def inst528 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 9 (reg s 9+1)).write 11 ((s.mem.read8 (reg s 9)).setWidth 64),pc := s.pc+4}

theorem at_inst528 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 528)
    (access : s.mem.canRead (reg s 9) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 132 s] s (inst528 s) := by
  apply wrapperAt e.geometry (size os _) ⟨132,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨132,by decide⟩ = .ldr .W32 .B8 false (.gpr 11) (.PostIndex (.gpr 9) 1) from rfl]
  change s.mem.canRead (s.regs.read 9#5) 1 = true at access
  evaluateScalar inst528
  all_goals try rfl

def inst532 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 21+1),mem := s.mem.write8 (reg s 21) ((reg s 11).setWidth 8),pc := s.pc+4}

theorem at_inst532 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 532)
    (access : s.mem.canWrite (reg s 21) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 133 s] s (inst532 s) := by
  apply wrapperAt e.geometry (size os _) ⟨133,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨133,by decide⟩ = .str .B8 (.gpr 11) (.PostIndex (.gpr 21) 1) from rfl]
  change s.mem.canWrite (s.regs.read 21#5) 1 = true at access
  evaluateScalar inst532
  all_goals try rfl

def inst536 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (AddWithCarry64 (reg s 10) (~~~1#64) true).1, pstate := (AddWithCarry64 (reg s 10) (~~~1#64) true).2, pc := s.pc+4}

theorem at_inst536 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 536) :
    Path engine os.profile a.b [observe a.b.entry 134 s] s (inst536 s) := by
  apply wrapperAt e.geometry (size os _) ⟨134,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨134,by decide⟩ = .addSubImm .W64 .SUBS (.gpr 10) (.gpr 10) 1 false from rfl]
  evaluateScalar inst536
  all_goals try rfl

def inst540 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-12)} else {s with pc := s.pc+4}

theorem at_inst540 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 540) :
    Path engine os.profile a.b [observe a.b.entry 135 s] s (inst540 s) := by
  apply wrapperAt e.geometry (size os _) ⟨135,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨135,by decide⟩ = .bCond .NE (-12) from rfl]
  evaluateScalar inst540
  all_goals try rfl

def inst704 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 9 (reg s 9+1)).write 11 ((s.mem.read8 (reg s 9)).setWidth 64),pc := s.pc+4}

theorem at_inst704 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 704)
    (access : s.mem.canRead (reg s 9) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 176 s] s (inst704 s) := by
  apply wrapperAt e.geometry (size os _) ⟨176,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨176,by decide⟩ = .ldr .W32 .B8 false (.gpr 11) (.PostIndex (.gpr 9) 1) from rfl]
  change s.mem.canRead (s.regs.read 9#5) 1 = true at access
  evaluateScalar inst704
  all_goals try rfl

def inst708 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 21+1),mem := s.mem.write8 (reg s 21) ((reg s 11).setWidth 8),pc := s.pc+4}

theorem at_inst708 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 708)
    (access : s.mem.canWrite (reg s 21) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 177 s] s (inst708 s) := by
  apply wrapperAt e.geometry (size os _) ⟨177,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨177,by decide⟩ = .str .B8 (.gpr 11) (.PostIndex (.gpr 21) 1) from rfl]
  change s.mem.canWrite (s.regs.read 21#5) 1 = true at access
  evaluateScalar inst708
  all_goals try rfl

def inst712 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (AddWithCarry64 (reg s 10) (~~~1#64) true).1, pstate := (AddWithCarry64 (reg s 10) (~~~1#64) true).2, pc := s.pc+4}

theorem at_inst712 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 712) :
    Path engine os.profile a.b [observe a.b.entry 178 s] s (inst712 s) := by
  apply wrapperAt e.geometry (size os _) ⟨178,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨178,by decide⟩ = .addSubImm .W64 .SUBS (.gpr 10) (.gpr 10) 1 false from rfl]
  evaluateScalar inst712
  all_goals try rfl

def inst716 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-12)} else {s with pc := s.pc+4}

theorem at_inst716 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 716) :
    Path engine os.profile a.b [observe a.b.entry 179 s] s (inst716 s) := by
  apply wrapperAt e.geometry (size os _) ⟨179,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨179,by decide⟩ = .bCond .NE (-12) from rfl]
  evaluateScalar inst716
  all_goals try rfl

def inst752 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 9 (reg s 9+1)).write 11 ((s.mem.read8 (reg s 9)).setWidth 64),pc := s.pc+4}

theorem at_inst752 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 752)
    (access : s.mem.canRead (reg s 9) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 188 s] s (inst752 s) := by
  apply wrapperAt e.geometry (size os _) ⟨188,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨188,by decide⟩ = .ldr .W32 .B8 false (.gpr 11) (.PostIndex (.gpr 9) 1) from rfl]
  change s.mem.canRead (s.regs.read 9#5) 1 = true at access
  evaluateScalar inst752
  all_goals try rfl

def inst756 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 21+1),mem := s.mem.write8 (reg s 21) ((reg s 11).setWidth 8),pc := s.pc+4}

theorem at_inst756 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 756)
    (access : s.mem.canWrite (reg s 21) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 189 s] s (inst756 s) := by
  apply wrapperAt e.geometry (size os _) ⟨189,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨189,by decide⟩ = .str .B8 (.gpr 11) (.PostIndex (.gpr 21) 1) from rfl]
  change s.mem.canWrite (s.regs.read 21#5) 1 = true at access
  evaluateScalar inst756
  all_goals try rfl

def inst760 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (AddWithCarry64 (reg s 10) (~~~1#64) true).1, pstate := (AddWithCarry64 (reg s 10) (~~~1#64) true).2, pc := s.pc+4}

theorem at_inst760 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 760) :
    Path engine os.profile a.b [observe a.b.entry 190 s] s (inst760 s) := by
  apply wrapperAt e.geometry (size os _) ⟨190,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨190,by decide⟩ = .addSubImm .W64 .SUBS (.gpr 10) (.gpr 10) 1 false from rfl]
  evaluateScalar inst760
  all_goals try rfl

def inst764 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-12)} else {s with pc := s.pc+4}

theorem at_inst764 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 764) :
    Path engine os.profile a.b [observe a.b.entry 191 s] s (inst764 s) := by
  apply wrapperAt e.geometry (size os _) ⟨191,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨191,by decide⟩ = .bCond .NE (-12) from rfl]
  evaluateScalar inst764
  all_goals try rfl

theorem loopAt0 (j : Field) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (loopPC j + 0))
    (access : s.mem.canRead (reg s 9) 1 = true) :
    Path engine os.profile a.b
      [⟨a.b.entry + BitVec.ofNat 64 (loopPC j + 0),4,(observe a.b.entry 54 s).data⟩] s (inst216 s) := by
  cases j
  · exact at_inst216 e f live pc access
  · exact at_inst264 e f live pc access
  · exact at_inst312 e f live pc access
  · exact at_inst480 e f live pc access
  · exact at_inst528 e f live pc access
  · exact at_inst704 e f live pc access
  · exact at_inst752 e f live pc access

theorem loopAt4 (j : Field) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (loopPC j + 4))
    (access : s.mem.canWrite (reg s 21) 1 = true) :
    Path engine os.profile a.b
      [⟨a.b.entry + BitVec.ofNat 64 (loopPC j + 4),4,(observe a.b.entry 55 s).data⟩] s (inst220 s) := by
  cases j
  · exact at_inst220 e f live pc access
  · exact at_inst268 e f live pc access
  · exact at_inst316 e f live pc access
  · exact at_inst484 e f live pc access
  · exact at_inst532 e f live pc access
  · exact at_inst708 e f live pc access
  · exact at_inst756 e f live pc access

theorem loopAt8 (j : Field) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (loopPC j + 8)) :
    Path engine os.profile a.b
      [⟨a.b.entry + BitVec.ofNat 64 (loopPC j + 8),4,(observe a.b.entry 56 s).data⟩] s (inst224 s) := by
  cases j
  · exact at_inst224 e f live pc
  · exact at_inst272 e f live pc
  · exact at_inst320 e f live pc
  · exact at_inst488 e f live pc
  · exact at_inst536 e f live pc
  · exact at_inst712 e f live pc
  · exact at_inst760 e f live pc

theorem loopAt12 (j : Field) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (loopPC j + 12)) :
    Path engine os.profile a.b
      [⟨a.b.entry + BitVec.ofNat 64 (loopPC j + 12),4,(observe a.b.entry 57 s).data⟩] s (inst228 s) := by
  cases j
  · exact at_inst228 e f live pc
  · exact at_inst276 e f live pc
  · exact at_inst324 e f live pc
  · exact at_inst492 e f live pc
  · exact at_inst540 e f live pc
  · exact at_inst716 e f live pc
  · exact at_inst764 e f live pc

end Quic.StreamOut.ARM64
