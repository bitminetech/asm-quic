import Proofs.QuicFramesOutARM64Moving

namespace Quic.FramesOut.ARM64

open Arm64
open Quic.Baseline Quic.FramesOut.Registered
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

def inst404 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 1 (reg s 1+1)).write 4 ((s.mem.read8 (reg s 1)).setWidth 64),pc := s.pc+4}

theorem at_inst404 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 404)
    (access : s.mem.canRead (reg s 1) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 101 s] s (inst404 s) := by
  apply wrapperAt e.geometry (size os _) ⟨101,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨101,by decide⟩ = .ldr .W32 .B8 false (.gpr 4) (.PostIndex (.gpr 1) 1) from rfl]
  change s.mem.canRead (s.regs.read 1#5) 1 = true at access
  evaluateScalar inst404
  all_goals try rfl

def inst408 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 0+1),mem := s.mem.write8 (reg s 0) ((reg s 4).setWidth 8),pc := s.pc+4}

theorem at_inst408 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 408)
    (access : s.mem.canWrite (reg s 0) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 102 s] s (inst408 s) := by
  apply wrapperAt e.geometry (size os _) ⟨102,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨102,by decide⟩ = .str .B8 (.gpr 4) (.PostIndex (.gpr 0) 1) from rfl]
  change s.mem.canWrite (s.regs.read 0#5) 1 = true at access
  evaluateScalar inst408
  all_goals try rfl

def inst412 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 0) (~~~(reg s 3)) true).2, pc := s.pc+4}

theorem at_inst412 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 412) :
    Path engine os.profile a.b [observe a.b.entry 103 s] s (inst412 s) := by
  apply wrapperAt e.geometry (size os _) ⟨103,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨103,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 0) (.gpr 3) .LSL 0 from rfl]
  evaluateScalar inst412
  all_goals try rfl

def inst416 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-12)} else {s with pc := s.pc+4}

theorem at_inst416 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 416) :
    Path engine os.profile a.b [observe a.b.entry 104 s] s (inst416 s) := by
  apply wrapperAt e.geometry (size os _) ⟨104,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨104,by decide⟩ = .bCond .NE (-12) from rfl]
  evaluateScalar inst416
  all_goals try rfl

def inst728 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 1 (reg s 1+1)).write 4 ((s.mem.read8 (reg s 1)).setWidth 64),pc := s.pc+4}

theorem at_inst728 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 728)
    (access : s.mem.canRead (reg s 1) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 182 s] s (inst728 s) := by
  apply wrapperAt e.geometry (size os _) ⟨182,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨182,by decide⟩ = .ldr .W32 .B8 false (.gpr 4) (.PostIndex (.gpr 1) 1) from rfl]
  change s.mem.canRead (s.regs.read 1#5) 1 = true at access
  evaluateScalar inst728
  all_goals try rfl

def inst732 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 0+1),mem := s.mem.write8 (reg s 0) ((reg s 4).setWidth 8),pc := s.pc+4}

theorem at_inst732 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 732)
    (access : s.mem.canWrite (reg s 0) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 183 s] s (inst732 s) := by
  apply wrapperAt e.geometry (size os _) ⟨183,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨183,by decide⟩ = .str .B8 (.gpr 4) (.PostIndex (.gpr 0) 1) from rfl]
  change s.mem.canWrite (s.regs.read 0#5) 1 = true at access
  evaluateScalar inst732
  all_goals try rfl

def inst736 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 0) (~~~(reg s 3)) true).2, pc := s.pc+4}

theorem at_inst736 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 736) :
    Path engine os.profile a.b [observe a.b.entry 184 s] s (inst736 s) := by
  apply wrapperAt e.geometry (size os _) ⟨184,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨184,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 0) (.gpr 3) .LSL 0 from rfl]
  evaluateScalar inst736
  all_goals try rfl

def inst740 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-12)} else {s with pc := s.pc+4}

theorem at_inst740 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 740) :
    Path engine os.profile a.b [observe a.b.entry 185 s] s (inst740 s) := by
  apply wrapperAt e.geometry (size os _) ⟨185,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨185,by decide⟩ = .bCond .NE (-12) from rfl]
  evaluateScalar inst740
  all_goals try rfl

theorem loopAt0 (j : VarField) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (loopPC j + 0))
    (access : s.mem.canRead (reg s 1) 1 = true) :
    Path engine os.profile a.b
      [⟨a.b.entry + BitVec.ofNat 64 (loopPC j + 0),4,(observe a.b.entry 101 s).data⟩] s (inst404 s) := by
  cases j
  · exact at_inst404 e f live pc access
  · exact at_inst728 e f live pc access

theorem loopAt4 (j : VarField) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (loopPC j + 4))
    (access : s.mem.canWrite (reg s 0) 1 = true) :
    Path engine os.profile a.b
      [⟨a.b.entry + BitVec.ofNat 64 (loopPC j + 4),4,(observe a.b.entry 102 s).data⟩] s (inst408 s) := by
  cases j
  · exact at_inst408 e f live pc access
  · exact at_inst732 e f live pc access

theorem loopAt8 (j : VarField) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (loopPC j + 8)) :
    Path engine os.profile a.b
      [⟨a.b.entry + BitVec.ofNat 64 (loopPC j + 8),4,(observe a.b.entry 103 s).data⟩] s (inst412 s) := by
  cases j
  · exact at_inst412 e f live pc
  · exact at_inst736 e f live pc

theorem loopAt12 (j : VarField) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (loopPC j + 12)) :
    Path engine os.profile a.b
      [⟨a.b.entry + BitVec.ofNat 64 (loopPC j + 12),4,(observe a.b.entry 104 s).data⟩] s (inst416 s) := by
  cases j
  · exact at_inst416 e f live pc
  · exact at_inst740 e f live pc

end Quic.FramesOut.ARM64
