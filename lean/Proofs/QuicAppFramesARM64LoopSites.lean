import Proofs.QuicAppFramesARM64Moving

namespace Quic.AppFrames.ARM64

open Arm64
open Quic.Baseline Quic.AppFrames.Registered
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

def inst392 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 9 (reg s 9+1)).write 11 ((s.mem.read8 (reg s 9)).setWidth 64),pc := s.pc+4}

theorem at_inst392 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 392)
    (access : s.mem.canRead (reg s 9) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 98 s] s (inst392 s) := by
  apply wrapperAt e.geometry (size os _) ⟨98,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨98,by decide⟩ = .ldr .W32 .B8 false (.gpr 11) (.PostIndex (.gpr 9) 1) from rfl]
  change s.mem.canRead (s.regs.read 9#5) 1 = true at access
  evaluateScalar inst392
  all_goals try rfl

def inst396 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 21+1),mem := s.mem.write8 (reg s 21) ((reg s 11).setWidth 8),pc := s.pc+4}

theorem at_inst396 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 396)
    (access : s.mem.canWrite (reg s 21) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 99 s] s (inst396 s) := by
  apply wrapperAt e.geometry (size os _) ⟨99,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨99,by decide⟩ = .str .B8 (.gpr 11) (.PostIndex (.gpr 21) 1) from rfl]
  change s.mem.canWrite (s.regs.read 21#5) 1 = true at access
  evaluateScalar inst396
  all_goals try rfl

def inst400 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (AddWithCarry64 (reg s 10) (~~~1#64) true).1, pstate := (AddWithCarry64 (reg s 10) (~~~1#64) true).2, pc := s.pc+4}

theorem at_inst400 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 400) :
    Path engine os.profile a.b [observe a.b.entry 100 s] s (inst400 s) := by
  apply wrapperAt e.geometry (size os _) ⟨100,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨100,by decide⟩ = .addSubImm .W64 .SUBS (.gpr 10) (.gpr 10) 1 false from rfl]
  evaluateScalar inst400
  all_goals try rfl

def inst404 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-12)} else {s with pc := s.pc+4}

theorem at_inst404 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 404) :
    Path engine os.profile a.b [observe a.b.entry 101 s] s (inst404 s) := by
  apply wrapperAt e.geometry (size os _) ⟨101,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨101,by decide⟩ = .bCond .NE (-12) from rfl]
  evaluateScalar inst404
  all_goals try rfl

def inst548 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 9 (reg s 9+1)).write 11 ((s.mem.read8 (reg s 9)).setWidth 64),pc := s.pc+4}

theorem at_inst548 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 548)
    (access : s.mem.canRead (reg s 9) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 137 s] s (inst548 s) := by
  apply wrapperAt e.geometry (size os _) ⟨137,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨137,by decide⟩ = .ldr .W32 .B8 false (.gpr 11) (.PostIndex (.gpr 9) 1) from rfl]
  change s.mem.canRead (s.regs.read 9#5) 1 = true at access
  evaluateScalar inst548
  all_goals try rfl

def inst552 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 21+1),mem := s.mem.write8 (reg s 21) ((reg s 11).setWidth 8),pc := s.pc+4}

theorem at_inst552 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 552)
    (access : s.mem.canWrite (reg s 21) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 138 s] s (inst552 s) := by
  apply wrapperAt e.geometry (size os _) ⟨138,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨138,by decide⟩ = .str .B8 (.gpr 11) (.PostIndex (.gpr 21) 1) from rfl]
  change s.mem.canWrite (s.regs.read 21#5) 1 = true at access
  evaluateScalar inst552
  all_goals try rfl

def inst556 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (AddWithCarry64 (reg s 10) (~~~1#64) true).1, pstate := (AddWithCarry64 (reg s 10) (~~~1#64) true).2, pc := s.pc+4}

theorem at_inst556 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 556) :
    Path engine os.profile a.b [observe a.b.entry 139 s] s (inst556 s) := by
  apply wrapperAt e.geometry (size os _) ⟨139,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨139,by decide⟩ = .addSubImm .W64 .SUBS (.gpr 10) (.gpr 10) 1 false from rfl]
  evaluateScalar inst556
  all_goals try rfl

def inst560 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-12)} else {s with pc := s.pc+4}

theorem at_inst560 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 560) :
    Path engine os.profile a.b [observe a.b.entry 140 s] s (inst560 s) := by
  apply wrapperAt e.geometry (size os _) ⟨140,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨140,by decide⟩ = .bCond .NE (-12) from rfl]
  evaluateScalar inst560
  all_goals try rfl

def inst708 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 9 (reg s 9+1)).write 11 ((s.mem.read8 (reg s 9)).setWidth 64),pc := s.pc+4}

theorem at_inst708 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 708)
    (access : s.mem.canRead (reg s 9) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 177 s] s (inst708 s) := by
  apply wrapperAt e.geometry (size os _) ⟨177,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨177,by decide⟩ = .ldr .W32 .B8 false (.gpr 11) (.PostIndex (.gpr 9) 1) from rfl]
  change s.mem.canRead (s.regs.read 9#5) 1 = true at access
  evaluateScalar inst708
  all_goals try rfl

def inst712 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 21+1),mem := s.mem.write8 (reg s 21) ((reg s 11).setWidth 8),pc := s.pc+4}

theorem at_inst712 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 712)
    (access : s.mem.canWrite (reg s 21) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 178 s] s (inst712 s) := by
  apply wrapperAt e.geometry (size os _) ⟨178,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨178,by decide⟩ = .str .B8 (.gpr 11) (.PostIndex (.gpr 21) 1) from rfl]
  change s.mem.canWrite (s.regs.read 21#5) 1 = true at access
  evaluateScalar inst712
  all_goals try rfl

def inst716 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (AddWithCarry64 (reg s 10) (~~~1#64) true).1, pstate := (AddWithCarry64 (reg s 10) (~~~1#64) true).2, pc := s.pc+4}

theorem at_inst716 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 716) :
    Path engine os.profile a.b [observe a.b.entry 179 s] s (inst716 s) := by
  apply wrapperAt e.geometry (size os _) ⟨179,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨179,by decide⟩ = .addSubImm .W64 .SUBS (.gpr 10) (.gpr 10) 1 false from rfl]
  evaluateScalar inst716
  all_goals try rfl

def inst720 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-12)} else {s with pc := s.pc+4}

theorem at_inst720 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 720) :
    Path engine os.profile a.b [observe a.b.entry 180 s] s (inst720 s) := by
  apply wrapperAt e.geometry (size os _) ⟨180,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨180,by decide⟩ = .bCond .NE (-12) from rfl]
  evaluateScalar inst720
  all_goals try rfl

theorem loopAt0 (j : Field) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (loopPC j + 0))
    (access : s.mem.canRead (reg s 9) 1 = true) :
    Path engine os.profile a.b
      [⟨a.b.entry + BitVec.ofNat 64 (loopPC j + 0),4,(observe a.b.entry 98 s).data⟩] s (inst392 s) := by
  cases j
  · exact at_inst392 e f live pc access
  · exact at_inst548 e f live pc access
  · exact at_inst708 e f live pc access

theorem loopAt4 (j : Field) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (loopPC j + 4))
    (access : s.mem.canWrite (reg s 21) 1 = true) :
    Path engine os.profile a.b
      [⟨a.b.entry + BitVec.ofNat 64 (loopPC j + 4),4,(observe a.b.entry 99 s).data⟩] s (inst396 s) := by
  cases j
  · exact at_inst396 e f live pc access
  · exact at_inst552 e f live pc access
  · exact at_inst712 e f live pc access

theorem loopAt8 (j : Field) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (loopPC j + 8)) :
    Path engine os.profile a.b
      [⟨a.b.entry + BitVec.ofNat 64 (loopPC j + 8),4,(observe a.b.entry 100 s).data⟩] s (inst400 s) := by
  cases j
  · exact at_inst400 e f live pc
  · exact at_inst556 e f live pc
  · exact at_inst716 e f live pc

theorem loopAt12 (j : Field) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (loopPC j + 12)) :
    Path engine os.profile a.b
      [⟨a.b.entry + BitVec.ofNat 64 (loopPC j + 12),4,(observe a.b.entry 101 s).data⟩] s (inst404 s) := by
  cases j
  · exact at_inst404 e f live pc
  · exact at_inst560 e f live pc
  · exact at_inst720 e f live pc

end Quic.AppFrames.ARM64
