import Proofs.QuicFramesOutARM64FastCopy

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

def inst860 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 2) (~~~(8#64)) true).2,pc := s.pc+4}

theorem at_inst860 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 860) :
    Path engine os.profile a.b [observe a.b.entry 215 s] s (inst860 s) := by
  apply wrapperAt e.geometry (size os _) ⟨215,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨215,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false from rfl]
  evaluateScalar inst860
  all_goals try rfl

def inst864 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem at_inst864 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 864) :
    Path engine os.profile a.b [observe a.b.entry 216 s] s (inst864 s) := by
  apply wrapperAt e.geometry (size os _) ⟨216,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨216,by decide⟩ = .bCond .CC 20 from rfl]
  evaluateScalar inst864
  all_goals try rfl

def inst868 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 1 (reg s 1+8)).write 3 (s.mem.read64 (reg s 1)),pc := s.pc+4}

theorem at_inst868 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 868)
    (access : s.mem.canRead (reg s 1) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 217 s] s (inst868 s) := by
  apply wrapperAt e.geometry (size os _) ⟨217,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨217,by decide⟩ = .ldr .W64 .X64 false (.gpr 3) (.PostIndex (.gpr 1) 8) from rfl]
  change s.mem.canRead (s.regs.read 1#5) 8 = true at access
  evaluateScalar inst868
  all_goals try rfl

def inst872 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 0+8),mem := s.mem.write64 (reg s 0) (reg s 3),pc := s.pc+4}

theorem at_inst872 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 872)
    (access : s.mem.canWrite (reg s 0) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 218 s] s (inst872 s) := by
  apply wrapperAt e.geometry (size os _) ⟨218,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨218,by decide⟩ = .str .X64 (.gpr 3) (.PostIndex (.gpr 0) 8) from rfl]
  change s.mem.canWrite (s.regs.read 0#5) 8 = true at access
  evaluateScalar inst872
  all_goals try rfl

def inst876 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 2-8),pc := s.pc+4}

theorem at_inst876 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 876) :
    Path engine os.profile a.b [observe a.b.entry 219 s] s (inst876 s) := by
  apply wrapperAt e.geometry (size os _) ⟨219,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨219,by decide⟩ = .addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false from rfl]
  evaluateScalar inst876
  rw [← BitVec.add_assoc,BitVec.add_comm (1#64 + _)]
  all_goals try rfl

def inst880 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+(-20)}

theorem at_inst880 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 880) :
    Path engine os.profile a.b [observe a.b.entry 220 s] s (inst880 s) := by
  apply wrapperAt e.geometry (size os _) ⟨220,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨220,by decide⟩ = .b (-20) from rfl]
  evaluateScalar inst880
  all_goals try rfl

def inst884 (s : Arm64.State) : Arm64.State :=
  if reg s 2 = 0 then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem at_inst884 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 884) :
    Path engine os.profile a.b [observe a.b.entry 221 s] s (inst884 s) := by
  apply wrapperAt e.geometry (size os _) ⟨221,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨221,by decide⟩ = .cbz .W64 false (.gpr 2) 20 from rfl]
  evaluateScalar inst884
  all_goals try rfl

def inst888 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 1 (reg s 1+1)).write 3 ((s.mem.read8 (reg s 1)).setWidth 64),pc := s.pc+4}

theorem at_inst888 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 888)
    (access : s.mem.canRead (reg s 1) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 222 s] s (inst888 s) := by
  apply wrapperAt e.geometry (size os _) ⟨222,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨222,by decide⟩ = .ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1) from rfl]
  change s.mem.canRead (s.regs.read 1#5) 1 = true at access
  evaluateScalar inst888
  all_goals try rfl

def inst892 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 0+1),mem := s.mem.write8 (reg s 0) ((reg s 3).setWidth 8),pc := s.pc+4}

theorem at_inst892 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 892)
    (access : s.mem.canWrite (reg s 0) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 223 s] s (inst892 s) := by
  apply wrapperAt e.geometry (size os _) ⟨223,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨223,by decide⟩ = .str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1) from rfl]
  change s.mem.canWrite (s.regs.read 0#5) 1 = true at access
  evaluateScalar inst892
  all_goals try rfl

def inst896 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 2-1),pc := s.pc+4}

theorem at_inst896 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 896) :
    Path engine os.profile a.b [observe a.b.entry 224 s] s (inst896 s) := by
  apply wrapperAt e.geometry (size os _) ⟨224,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨224,by decide⟩ = .addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 1 false from rfl]
  evaluateScalar inst896
  rw [← BitVec.add_assoc,BitVec.add_comm (1#64 + _)]
  all_goals try rfl

def inst900 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+(-16)}

theorem at_inst900 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 900) :
    Path engine os.profile a.b [observe a.b.entry 225 s] s (inst900 s) := by
  apply wrapperAt e.geometry (size os _) ⟨225,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨225,by decide⟩ = .b (-16) from rfl]
  evaluateScalar inst900
  all_goals try rfl

end Quic.FramesOut.ARM64
