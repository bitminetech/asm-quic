import Proofs.QuicStreamFrameARM64LengthRun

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

def inst232 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+56) (reg s 12),pc := s.pc+4}

theorem at_inst232 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 232)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+56) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 58 s] s (inst232 s) := by
  apply wrapperAt e.geometry (size os _) ⟨58,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨58,by decide⟩ = .str .X64 (.gpr 12) (.Offset .sp 56) from rfl]
  simp at access
  evaluateScalar inst232
  all_goals try rfl

def inst236 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+40) (reg s 26),pc := s.pc+4}

theorem at_inst236 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 236)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+40) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 59 s] s (inst236 s) := by
  apply wrapperAt e.geometry (size os _) ⟨59,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨59,by decide⟩ = .str .X64 (.gpr 26) (.Offset .sp 40) from rfl]
  simp at access
  evaluateScalar inst236
  all_goals try rfl

def inst240 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9+reg s 10),pc := s.pc+4}

theorem at_inst240 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 240) :
    Path engine os.profile a.b [observe a.b.entry 60 s] s (inst240 s) := by
  apply wrapperAt e.geometry (size os _) ⟨60,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨60,by decide⟩ = .addSubShift .W64 .ADD (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst240
  rw [BitVec.add_comm]
  all_goals try rfl

def inst244 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 11 (reg s 24+reg s 10),pc := s.pc+4}

theorem at_inst244 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 244) :
    Path engine os.profile a.b [observe a.b.entry 61 s] s (inst244 s) := by
  apply wrapperAt e.geometry (size os _) ⟨61,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨61,by decide⟩ = .addSubShift .W64 .ADD (.gpr 11) (.gpr 24) (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst244
  rw [BitVec.add_comm]
  all_goals try rfl

def inst248 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 24 (reg s 24+reg s 26),pc := s.pc+4}

theorem at_inst248 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 248) :
    Path engine os.profile a.b [observe a.b.entry 62 s] s (inst248 s) := by
  apply wrapperAt e.geometry (size os _) ⟨62,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨62,by decide⟩ = .addSubShift .W64 .ADD (.gpr 24) (.gpr 24) (.gpr 26) .LSL 0 from rfl]
  evaluateScalar inst248
  rw [BitVec.add_comm]
  all_goals try rfl

def inst252 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp+104) (reg s 9)).write64 (s.sp+104+8) (reg s 11),pc := s.pc+4}

theorem at_inst252 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 252)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+104) 8 = true)
    (hi : s.mem.canWrite (s.sp+104+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 63 s] s (inst252 s) := by
  apply wrapperAt e.geometry (size os _) ⟨63,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨63,by decide⟩ = .stp .W64 (.gpr 9) (.gpr 11) (.Offset .sp 104) from rfl]
  simp at lo
  simp at hi
  evaluateScalar inst252
  all_goals try rfl

def inst256 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.sp+40),pc := s.pc+4}

theorem at_inst256 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 256) :
    Path engine os.profile a.b [observe a.b.entry 64 s] s (inst256 s) := by
  apply wrapperAt e.geometry (size os _) ⟨64,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨64,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) .sp 40 false from rfl]
  evaluateScalar inst256
  rw [BitVec.add_comm]
  all_goals try rfl

def inst260 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+48),pc := s.pc+4}

theorem at_inst260 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 260) :
    Path engine os.profile a.b [observe a.b.entry 65 s] s (inst260 s) := by
  apply wrapperAt e.geometry (size os _) ⟨65,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨65,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 48 false from rfl]
  evaluateScalar inst260
  rw [BitVec.add_comm]
  all_goals try rfl

end Quic.StreamFrame.ARM64
