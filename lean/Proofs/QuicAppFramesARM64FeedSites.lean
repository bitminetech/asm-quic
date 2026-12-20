import Proofs.QuicAppFramesARM64Walk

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

def inst384 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (s.sp+16)),pc := s.pc+4}

theorem at_inst384 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 384)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 96 s] s (inst384 s) := by
  apply wrapperAt e.geometry (size os _) ⟨96,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨96,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset .sp 16) from rfl]
  change s.mem.canRead (s.sp+16#64) 8 = true at access
  evaluateScalar inst384
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst388 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.sp+24),pc := s.pc+4}

theorem at_inst388 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 388) :
    Path engine os.profile a.b [observe a.b.entry 97 s] s (inst388 s) := by
  apply wrapperAt e.geometry (size os _) ⟨97,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨97,by decide⟩ = .addSubImm .W64 .ADD (.gpr 9) .sp 24 false from rfl]
  evaluateScalar inst388
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst540 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (s.sp+16)),pc := s.pc+4}

theorem at_inst540 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 540)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 135 s] s (inst540 s) := by
  apply wrapperAt e.geometry (size os _) ⟨135,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨135,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset .sp 16) from rfl]
  change s.mem.canRead (s.sp+16#64) 8 = true at access
  evaluateScalar inst540
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst544 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.sp+24),pc := s.pc+4}

theorem at_inst544 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 544) :
    Path engine os.profile a.b [observe a.b.entry 136 s] s (inst544 s) := by
  apply wrapperAt e.geometry (size os _) ⟨136,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨136,by decide⟩ = .addSubImm .W64 .ADD (.gpr 9) .sp 24 false from rfl]
  evaluateScalar inst544
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst700 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (s.sp+16)),pc := s.pc+4}

theorem at_inst700 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 700)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 175 s] s (inst700 s) := by
  apply wrapperAt e.geometry (size os _) ⟨175,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨175,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset .sp 16) from rfl]
  change s.mem.canRead (s.sp+16#64) 8 = true at access
  evaluateScalar inst700
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst704 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.sp+24),pc := s.pc+4}

theorem at_inst704 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 704) :
    Path engine os.profile a.b [observe a.b.entry 176 s] s (inst704 s) := by
  apply wrapperAt e.geometry (size os _) ⟨176,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨176,by decide⟩ = .addSubImm .W64 .ADD (.gpr 9) .sp 24 false from rfl]
  evaluateScalar inst704
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

end Quic.AppFrames.ARM64
