import Proofs.QuicStreamFrameARM64Check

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

def inst460 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (reg s 25) (reg s 26)).write64 (reg s 25+8) (reg s 24),pc := s.pc+4}

theorem at_inst460 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 460)
    (lo : s.mem.canWrite (reg s 25) 8 = true) (hi : s.mem.canWrite (reg s 25+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 115 s] s (inst460 s) := by
  apply wrapperAt e.geometry (size os _) ⟨115,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨115,by decide⟩ = .stp .W64 (.gpr 26) (.gpr 24) (.Offset (.gpr 25) 0) from rfl]
  change s.mem.canWrite (s.regs.read 25) 8 = true at lo
  change s.mem.canWrite (s.regs.read 25+8#64) 8 = true at hi
  simp at lo hi
  evaluateScalar inst460
  all_goals try rfl

def inst464 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+28}

theorem at_inst464 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 464) :
    Path engine os.profile a.b [observe a.b.entry 116 s] s (inst464 s) := by
  apply wrapperAt e.geometry (size os _) ⟨116,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨116,by decide⟩ = .b 28 from rfl]
  evaluateScalar inst464
  all_goals try rfl

def inst468 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (reg s 25) 0).write64 (reg s 25+8) 0,pc := s.pc+4}

theorem at_inst468 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 468)
    (lo : s.mem.canWrite (reg s 25) 8 = true) (hi : s.mem.canWrite (reg s 25+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 117 s] s (inst468 s) := by
  apply wrapperAt e.geometry (size os _) ⟨117,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨117,by decide⟩ = .stp .W64 .xzr .xzr (.Offset (.gpr 25) 0) from rfl]
  change s.mem.canWrite (s.regs.read 25) 8 = true at lo
  change s.mem.canWrite (s.regs.read 25+8#64) 8 = true at hi
  simp at lo hi
  evaluateScalar inst468
  all_goals try rfl

def inst472 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 0,pc := s.pc+4}

theorem at_inst472 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 472) :
    Path engine os.profile a.b [observe a.b.entry 118 s] s (inst472 s) := by
  apply wrapperAt e.geometry (size os _) ⟨118,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨118,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 0 0 from rfl]
  evaluateScalar inst472
  all_goals try rfl

def inst476 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+16}

theorem at_inst476 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 476) :
    Path engine os.profile a.b [observe a.b.entry 119 s] s (inst476 s) := by
  apply wrapperAt e.geometry (size os _) ⟨119,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨119,by decide⟩ = .b 16 from rfl]
  evaluateScalar inst476
  all_goals try rfl

def inst480 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 1,pc := s.pc+4}

theorem at_inst480 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 480) :
    Path engine os.profile a.b [observe a.b.entry 120 s] s (inst480 s) := by
  apply wrapperAt e.geometry (size os _) ⟨120,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨120,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 1 0 from rfl]
  evaluateScalar inst480
  all_goals try rfl

def inst484 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+8}

theorem at_inst484 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 484) :
    Path engine os.profile a.b [observe a.b.entry 121 s] s (inst484 s) := by
  apply wrapperAt e.geometry (size os _) ⟨121,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨121,by decide⟩ = .b 8 from rfl]
  evaluateScalar inst484
  all_goals try rfl

def inst488 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 2,pc := s.pc+4}

theorem at_inst488 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 488) :
    Path engine os.profile a.b [observe a.b.entry 122 s] s (inst488 s) := by
  apply wrapperAt e.geometry (size os _) ⟨122,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨122,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 2 0 from rfl]
  evaluateScalar inst488
  all_goals try rfl

end Quic.StreamFrame.ARM64
