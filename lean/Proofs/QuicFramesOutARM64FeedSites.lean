import Proofs.QuicFramesOutARM64ThroughError
import Proofs.QuicFramesOutARM64Walk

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

def inst380 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+8} else {s with pc := s.pc+4}

theorem at_inst380 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 380) :
    Path engine os.profile a.b [observe a.b.entry 95 s] s (inst380 s) := by
  apply wrapperAt e.geometry (size os _) ⟨95,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨95,by decide⟩ = .cbz .W64 false (.gpr 0) 8 from rfl]
  evaluateScalar inst380
  all_goals try rfl

def inst388 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+64)),pc := s.pc+4}

theorem at_inst388 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 388)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+64) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 97 s] s (inst388 s) := by
  apply wrapperAt e.geometry (size os _) ⟨97,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨97,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 64) from rfl]
  change s.mem.canRead (s.sp+64#64) 8 = true at access
  evaluateScalar inst388
  all_goals rw [BitVec.add_comm]
  all_goals try rfl

def inst392 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+56),pc := s.pc+4}

theorem at_inst392 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 392) :
    Path engine os.profile a.b [observe a.b.entry 98 s] s (inst392 s) := by
  apply wrapperAt e.geometry (size os _) ⟨98,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨98,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 56 false from rfl]
  evaluateScalar inst392
  all_goals rw [BitVec.add_comm]
  all_goals try rfl

def inst396 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.mem.read64 (s.sp+48)),pc := s.pc+4}

theorem at_inst396 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 396)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 99 s] s (inst396 s) := by
  apply wrapperAt e.geometry (size os _) ⟨99,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨99,by decide⟩ = .ldr .W64 .X64 false (.gpr 2) (.Offset .sp 48) from rfl]
  change s.mem.canRead (s.sp+48#64) 8 = true at access
  evaluateScalar inst396
  all_goals rw [BitVec.add_comm]
  all_goals try rfl

def inst400 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 3 (reg s 0 + reg s 2),pc := s.pc+4}

theorem at_inst400 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 400) :
    Path engine os.profile a.b [observe a.b.entry 100 s] s (inst400 s) := by
  apply wrapperAt e.geometry (size os _) ⟨100,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨100,by decide⟩ = .addSubShift .W64 .ADD (.gpr 3) (.gpr 0) (.gpr 2) .LSL 0 from rfl]
  evaluateScalar inst400
  all_goals rw [BitVec.add_comm]
  all_goals try rfl

def inst704 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+8} else {s with pc := s.pc+4}

theorem at_inst704 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 704) :
    Path engine os.profile a.b [observe a.b.entry 176 s] s (inst704 s) := by
  apply wrapperAt e.geometry (size os _) ⟨176,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨176,by decide⟩ = .cbz .W64 false (.gpr 0) 8 from rfl]
  evaluateScalar inst704
  all_goals try rfl

def inst712 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+64)),pc := s.pc+4}

theorem at_inst712 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 712)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+64) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 178 s] s (inst712 s) := by
  apply wrapperAt e.geometry (size os _) ⟨178,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨178,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 64) from rfl]
  change s.mem.canRead (s.sp+64#64) 8 = true at access
  evaluateScalar inst712
  all_goals rw [BitVec.add_comm]
  all_goals try rfl

def inst716 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+56),pc := s.pc+4}

theorem at_inst716 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 716) :
    Path engine os.profile a.b [observe a.b.entry 179 s] s (inst716 s) := by
  apply wrapperAt e.geometry (size os _) ⟨179,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨179,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 56 false from rfl]
  evaluateScalar inst716
  all_goals rw [BitVec.add_comm]
  all_goals try rfl

def inst720 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.mem.read64 (s.sp+48)),pc := s.pc+4}

theorem at_inst720 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 720)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 180 s] s (inst720 s) := by
  apply wrapperAt e.geometry (size os _) ⟨180,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨180,by decide⟩ = .ldr .W64 .X64 false (.gpr 2) (.Offset .sp 48) from rfl]
  change s.mem.canRead (s.sp+48#64) 8 = true at access
  evaluateScalar inst720
  all_goals rw [BitVec.add_comm]
  all_goals try rfl

def inst724 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 3 (reg s 0 + reg s 2),pc := s.pc+4}

theorem at_inst724 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 724) :
    Path engine os.profile a.b [observe a.b.entry 181 s] s (inst724 s) := by
  apply wrapperAt e.geometry (size os _) ⟨181,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨181,by decide⟩ = .addSubShift .W64 .ADD (.gpr 3) (.gpr 0) (.gpr 2) .LSL 0 from rfl]
  evaluateScalar inst724
  all_goals rw [BitVec.add_comm]
  all_goals try rfl

end Quic.FramesOut.ARM64
