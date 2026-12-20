import Proofs.QuicStreamFrameARM64Moving

namespace Quic.StreamFrame.ARM64

open Arm64
open Quic.Baseline Quic.StreamFrame.Registered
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

def inst344 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 11 (reg s 11+1)).write 9 ((s.mem.read8 (reg s 11)).setWidth 64),pc := s.pc+4}

theorem at_inst344 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 344)
    (access : s.mem.canRead (reg s 11) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 86 s] s (inst344 s) := by
  apply wrapperAt e.geometry (size os _) ⟨86,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨86,by decide⟩ = .ldr .W32 .B8 false (.gpr 9) (.PostIndex (.gpr 11) 1) from rfl]
  change s.mem.canRead (s.regs.read 11#5) 1 = true at access
  evaluateScalar inst344
  all_goals try rfl

def inst348 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 21+1),mem := s.mem.write8 (reg s 21) ((reg s 9).setWidth 8),pc := s.pc+4}

theorem at_inst348 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 348)
    (access : s.mem.canWrite (reg s 21) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 87 s] s (inst348 s) := by
  apply wrapperAt e.geometry (size os _) ⟨87,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨87,by decide⟩ = .str .B8 (.gpr 9) (.PostIndex (.gpr 21) 1) from rfl]
  change s.mem.canWrite (s.regs.read 21#5) 1 = true at access
  evaluateScalar inst348
  all_goals try rfl

def inst352 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 12 (AddWithCarry64 (reg s 12) (~~~1#64) true).1, pstate := (AddWithCarry64 (reg s 12) (~~~1#64) true).2, pc := s.pc+4}

theorem at_inst352 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 352) :
    Path engine os.profile a.b [observe a.b.entry 88 s] s (inst352 s) := by
  apply wrapperAt e.geometry (size os _) ⟨88,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨88,by decide⟩ = .addSubImm .W64 .SUBS (.gpr 12) (.gpr 12) 1 false from rfl]
  evaluateScalar inst352
  all_goals try rfl

def inst356 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-12)} else {s with pc := s.pc+4}

theorem at_inst356 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 356) :
    Path engine os.profile a.b [observe a.b.entry 89 s] s (inst356 s) := by
  apply wrapperAt e.geometry (size os _) ⟨89,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨89,by decide⟩ = .bCond .NE (-12) from rfl]
  evaluateScalar inst356
  all_goals try rfl

def inst368 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 11 (reg s 11+1)).write 9 ((s.mem.read8 (reg s 11)).setWidth 64),pc := s.pc+4}

theorem at_inst368 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 368)
    (access : s.mem.canRead (reg s 11) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 92 s] s (inst368 s) := by
  apply wrapperAt e.geometry (size os _) ⟨92,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨92,by decide⟩ = .ldr .W32 .B8 false (.gpr 9) (.PostIndex (.gpr 11) 1) from rfl]
  change s.mem.canRead (s.regs.read 11#5) 1 = true at access
  evaluateScalar inst368
  all_goals try rfl

def inst372 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 21+1),mem := s.mem.write8 (reg s 21) ((reg s 9).setWidth 8),pc := s.pc+4}

theorem at_inst372 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 372)
    (access : s.mem.canWrite (reg s 21) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 93 s] s (inst372 s) := by
  apply wrapperAt e.geometry (size os _) ⟨93,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨93,by decide⟩ = .str .B8 (.gpr 9) (.PostIndex (.gpr 21) 1) from rfl]
  change s.mem.canWrite (s.regs.read 21#5) 1 = true at access
  evaluateScalar inst372
  all_goals try rfl

def inst376 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 12 (AddWithCarry64 (reg s 12) (~~~1#64) true).1, pstate := (AddWithCarry64 (reg s 12) (~~~1#64) true).2, pc := s.pc+4}

theorem at_inst376 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 376) :
    Path engine os.profile a.b [observe a.b.entry 94 s] s (inst376 s) := by
  apply wrapperAt e.geometry (size os _) ⟨94,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨94,by decide⟩ = .addSubImm .W64 .SUBS (.gpr 12) (.gpr 12) 1 false from rfl]
  evaluateScalar inst376
  all_goals try rfl

def inst380 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-12)} else {s with pc := s.pc+4}

theorem at_inst380 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 380) :
    Path engine os.profile a.b [observe a.b.entry 95 s] s (inst380 s) := by
  apply wrapperAt e.geometry (size os _) ⟨95,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨95,by decide⟩ = .bCond .NE (-12) from rfl]
  evaluateScalar inst380
  all_goals try rfl

theorem loopAt0 (j : Field) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (loopPC j + 0))
    (access : s.mem.canRead (reg s 11) 1 = true) :
    Path engine os.profile a.b
      [⟨a.b.entry + BitVec.ofNat 64 (loopPC j + 0),4,(observe a.b.entry 86 s).data⟩] s (inst344 s) := by
  cases j
  · exact at_inst344 e f live pc access
  · exact at_inst368 e f live pc access

theorem loopAt4 (j : Field) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (loopPC j + 4))
    (access : s.mem.canWrite (reg s 21) 1 = true) :
    Path engine os.profile a.b
      [⟨a.b.entry + BitVec.ofNat 64 (loopPC j + 4),4,(observe a.b.entry 87 s).data⟩] s (inst348 s) := by
  cases j
  · exact at_inst348 e f live pc access
  · exact at_inst372 e f live pc access

theorem loopAt8 (j : Field) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (loopPC j + 8)) :
    Path engine os.profile a.b
      [⟨a.b.entry + BitVec.ofNat 64 (loopPC j + 8),4,(observe a.b.entry 88 s).data⟩] s (inst352 s) := by
  cases j
  · exact at_inst352 e f live pc
  · exact at_inst376 e f live pc

theorem loopAt12 (j : Field) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (loopPC j + 12)) :
    Path engine os.profile a.b
      [⟨a.b.entry + BitVec.ofNat 64 (loopPC j + 12),4,(observe a.b.entry 89 s).data⟩] s (inst356 s) := by
  cases j
  · exact at_inst356 e f live pc
  · exact at_inst380 e f live pc

end Quic.StreamFrame.ARM64
