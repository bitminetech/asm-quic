import Proofs.QuicFramesOutARM64Active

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

def inst452 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 2,pc := s.pc+4}

theorem at_inst452 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 452) :
    Path engine os.profile a.b [observe a.b.entry 113 s] s (inst452 s) := by
  apply wrapperAt e.geometry (size os _) ⟨113,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨113,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 1) 2 0 from rfl]
  evaluateScalar inst452
  all_goals try rfl

def inst456 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+192) (reg s 1),pc := s.pc+4}

theorem at_inst456 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 456)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+192) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 114 s] s (inst456 s) := by
  apply wrapperAt e.geometry (size os _) ⟨114,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨114,by decide⟩ = .str .X64 (.gpr 1) (.Offset .sp 192) from rfl]
  change s.mem.canWrite (s.sp + 192#64) 8 = true at access
  evaluateScalar inst456
  all_goals try rfl

def inst460 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.sp+192),pc := s.pc+4}

theorem at_inst460 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 460) :
    Path engine os.profile a.b [observe a.b.entry 115 s] s (inst460 s) := by
  apply wrapperAt e.geometry (size os _) ⟨115,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨115,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) .sp 192 false from rfl]
  evaluateScalar inst460
  all_goals rw [BitVec.add_comm]
  all_goals try rfl

def inst464 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+200),pc := s.pc+4}

theorem at_inst464 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 464) :
    Path engine os.profile a.b [observe a.b.entry 116 s] s (inst464 s) := by
  apply wrapperAt e.geometry (size os _) ⟨116,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨116,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 200 false from rfl]
  evaluateScalar inst464
  all_goals rw [BitVec.add_comm]
  all_goals try rfl

def inst500 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 1,pc := s.pc+4}

theorem at_inst500 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 500) :
    Path engine os.profile a.b [observe a.b.entry 125 s] s (inst500 s) := by
  apply wrapperAt e.geometry (size os _) ⟨125,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨125,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 1) 1 0 from rfl]
  evaluateScalar inst500
  all_goals try rfl

def inst504 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+192) (reg s 1),pc := s.pc+4}

theorem at_inst504 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 504)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+192) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 126 s] s (inst504 s) := by
  apply wrapperAt e.geometry (size os _) ⟨126,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨126,by decide⟩ = .str .X64 (.gpr 1) (.Offset .sp 192) from rfl]
  change s.mem.canWrite (s.sp + 192#64) 8 = true at access
  evaluateScalar inst504
  all_goals try rfl

def inst508 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.sp+192),pc := s.pc+4}

theorem at_inst508 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 508) :
    Path engine os.profile a.b [observe a.b.entry 127 s] s (inst508 s) := by
  apply wrapperAt e.geometry (size os _) ⟨127,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨127,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) .sp 192 false from rfl]
  evaluateScalar inst508
  all_goals rw [BitVec.add_comm]
  all_goals try rfl

def inst512 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+200),pc := s.pc+4}

theorem at_inst512 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 512) :
    Path engine os.profile a.b [observe a.b.entry 128 s] s (inst512 s) := by
  apply wrapperAt e.geometry (size os _) ⟨128,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨128,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 200 false from rfl]
  evaluateScalar inst512
  all_goals rw [BitVec.add_comm]
  all_goals try rfl

end Quic.FramesOut.ARM64
