import Proofs.QuicStreamFrameARM64Move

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

def inst56 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 19 (s.mem.read64 (reg s 22+32)),pc := s.pc+4}

theorem at_inst56 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 56)
    (access : s.mem.canRead (reg s 22+32) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 14 s] s (inst56 s) := by
  apply wrapperAt e.geometry (size os _) ⟨14,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨14,by decide⟩ = .ldr .W64 .X64 false (.gpr 19) (.Offset (.gpr 22) 32) from rfl]
  change s.mem.canRead (s.regs.read 22+32) 8 = true at access
  simp at access
  evaluateScalar inst56
  all_goals try rfl

def inst60 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 19 (reg s 27+reg s 19),pc := s.pc+4}

theorem at_inst60 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 60) :
    Path engine os.profile a.b [observe a.b.entry 15 s] s (inst60 s) := by
  apply wrapperAt e.geometry (size os _) ⟨15,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨15,by decide⟩ = .addSubShift .W64 .ADD (.gpr 19) (.gpr 27) (.gpr 19) .LSL 0 from rfl]
  evaluateScalar inst60
  rw [BitVec.add_comm]
  all_goals try rfl

def inst64 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 26 (reg s 22+40),pc := s.pc+4}

theorem at_inst64 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 64) :
    Path engine os.profile a.b [observe a.b.entry 16 s] s (inst64 s) := by
  apply wrapperAt e.geometry (size os _) ⟨16,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨16,by decide⟩ = .addSubImm .W64 .ADD (.gpr 26) (.gpr 22) 40 false from rfl]
  evaluateScalar inst64
  rw [BitVec.add_comm]
  all_goals try rfl

def inst68 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 1,pc := s.pc+4}

theorem at_inst68 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 68) :
    Path engine os.profile a.b [observe a.b.entry 17 s] s (inst68 s) := by
  apply wrapperAt e.geometry (size os _) ⟨17,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨17,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 1 0 from rfl]
  evaluateScalar inst68
  all_goals try rfl

def inst72 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+112) (reg s 9),pc := s.pc+4}

theorem at_inst72 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 72)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+112) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 18 s] s (inst72 s) := by
  apply wrapperAt e.geometry (size os _) ⟨18,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨18,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 112) from rfl]
  change s.mem.canWrite (s.sp + 112#64) 8 = true at access
  evaluateScalar inst72
  all_goals try rfl

def inst76 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 19),pc := s.pc+4}

theorem at_inst76 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 76) :
    Path engine os.profile a.b [observe a.b.entry 19 s] s (inst76 s) := by
  apply wrapperAt e.geometry (size os _) ⟨19,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨19,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0 from rfl]
  evaluateScalar inst76
  all_goals try rfl

def inst80 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 23+40),pc := s.pc+4}

theorem at_inst80 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 80) :
    Path engine os.profile a.b [observe a.b.entry 20 s] s (inst80 s) := by
  apply wrapperAt e.geometry (size os _) ⟨20,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨20,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 40 false from rfl]
  evaluateScalar inst80
  rw [BitVec.add_comm]
  all_goals try rfl

def inst84 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 26),pc := s.pc+4}

theorem at_inst84 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 84) :
    Path engine os.profile a.b [observe a.b.entry 21 s] s (inst84 s) := by
  apply wrapperAt e.geometry (size os _) ⟨21,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨21,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 26) 0 false from rfl]
  evaluateScalar inst84
  all_goals try rfl

def inst88 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 3 (s.sp+112),pc := s.pc+4}

theorem at_inst88 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 88) :
    Path engine os.profile a.b [observe a.b.entry 22 s] s (inst88 s) := by
  apply wrapperAt e.geometry (size os _) ⟨22,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨22,by decide⟩ = .addSubImm .W64 .ADD (.gpr 3) .sp 112 false from rfl]
  evaluateScalar inst88
  rw [BitVec.add_comm]
  all_goals try rfl

def inst92 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 4 (s.sp+120),pc := s.pc+4}

theorem at_inst92 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 92) :
    Path engine os.profile a.b [observe a.b.entry 23 s] s (inst92 s) := by
  apply wrapperAt e.geometry (size os _) ⟨23,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨23,by decide⟩ = .addSubImm .W64 .ADD (.gpr 4) .sp 120 false from rfl]
  evaluateScalar inst92
  rw [BitVec.add_comm]
  all_goals try rfl

end Quic.StreamFrame.ARM64
