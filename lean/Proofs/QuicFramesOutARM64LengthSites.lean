import Proofs.QuicFramesOutARM64LengthRun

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

def inst744 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 9 (s.mem.read64 (s.sp+80))).write 12 (s.mem.read64 (s.sp+80+8)), pc := s.pc+4}

theorem at_inst744 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 744)
    (al : s.spAligned = true) (lo : s.mem.canRead (s.sp+80) 8 = true)
    (hi : s.mem.canRead (s.sp+80+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 186 s] s (inst744 s) := by
  apply wrapperAt e.geometry (size os _) ⟨186,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨186,by decide⟩ = .ldp .W64 false (.gpr 9) (.gpr 12) (.Offset .sp 80) from rfl]
  try simp at lo
  try simp at hi
  evaluateScalar inst744
  all_goals try rfl

def inst748 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 12),pc := s.pc+4}

theorem at_inst748 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 748) :
    Path engine os.profile a.b [observe a.b.entry 187 s] s (inst748 s) := by
  apply wrapperAt e.geometry (size os _) ⟨187,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨187,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 12) .LSL 0 from rfl]
  evaluateScalar inst748
  all_goals try rfl

def inst752 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 s.sp (reg s 1),pc := s.pc+4}

theorem at_inst752 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 752)
    (al : s.spAligned = true) (access : s.mem.canWrite s.sp 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 188 s] s (inst752 s) := by
  apply wrapperAt e.geometry (size os _) ⟨188,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨188,by decide⟩ = .str .X64 (.gpr 1) (.Offset .sp 0) from rfl]
  evaluateScalar inst752
  all_goals try rfl

def inst756 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+16) (reg s 0),pc := s.pc+4}

theorem at_inst756 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 756)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 189 s] s (inst756 s) := by
  apply wrapperAt e.geometry (size os _) ⟨189,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨189,by decide⟩ = .str .X64 (.gpr 0) (.Offset .sp 16) from rfl]
  change s.mem.canWrite (s.sp+16#64) 8 = true at access
  evaluateScalar inst756
  all_goals try rfl

def inst760 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.sp+0),pc := s.pc+4}

theorem at_inst760 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 760) :
    Path engine os.profile a.b [observe a.b.entry 190 s] s (inst760 s) := by
  apply wrapperAt e.geometry (size os _) ⟨190,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨190,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) .sp 0 false from rfl]
  evaluateScalar inst760
  all_goals try simp
  all_goals try rfl

def inst764 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+8),pc := s.pc+4}

theorem at_inst764 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 764) :
    Path engine os.profile a.b [observe a.b.entry 191 s] s (inst764 s) := by
  apply wrapperAt e.geometry (size os _) ⟨191,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨191,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 8 false from rfl]
  evaluateScalar inst764
  all_goals try simp [BitVec.add_comm]
  all_goals try rfl

end Quic.FramesOut.ARM64
