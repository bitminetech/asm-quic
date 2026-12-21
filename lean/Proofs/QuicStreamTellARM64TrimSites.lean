import Proofs.QuicStreamTellARM64Compact

namespace Quic.StreamTell.ARM64

open Arm64
open Quic.Baseline Quic.StreamTell.Registered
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

def inst476 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (reg s 10-reg s 24),pc := s.pc+4}

theorem at_inst476 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 476) :
    Path engine os.profile a.b [observe a.b.entry 119 s] s (inst476 s) := by
  apply wrapperAt e.geometry (size os _) ⟨119,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨119,by decide⟩ = .addSubShift .W64 .SUB (.gpr 10) (.gpr 10) (.gpr 24) .LSL 0 from rfl]
  evaluateScalar inst476
  rw [BitVec.neg_eq_not_add]
  ac_rfl
  all_goals try rfl

def inst480 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 22+16) (reg s 10),pc := s.pc+4}

theorem at_inst480 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 480)
    (access : s.mem.canWrite (reg s 22+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 120 s] s (inst480 s) := by
  apply wrapperAt e.geometry (size os _) ⟨120,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨120,by decide⟩ = .str .X64 (.gpr 10) (.Offset (.gpr 22) 16) from rfl]
  change s.mem.canWrite (s.regs.read 22+16) 8 = true at access
  simp at access
  evaluateScalar inst480
  all_goals try rfl

def inst484 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 22+8)),pc := s.pc+4}

theorem at_inst484 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 484)
    (access : s.mem.canRead (reg s 22+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 121 s] s (inst484 s) := by
  apply wrapperAt e.geometry (size os _) ⟨121,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨121,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 8) from rfl]
  change s.mem.canRead (s.regs.read 22+8) 8 = true at access
  simp at access
  evaluateScalar inst484
  all_goals try rfl

def inst488 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9+reg s 24),pc := s.pc+4}

theorem at_inst488 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 488) :
    Path engine os.profile a.b [observe a.b.entry 122 s] s (inst488 s) := by
  apply wrapperAt e.geometry (size os _) ⟨122,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨122,by decide⟩ = .addSubShift .W64 .ADD (.gpr 9) (.gpr 9) (.gpr 24) .LSL 0 from rfl]
  evaluateScalar inst488
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst492 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 22+8) (reg s 9),pc := s.pc+4}

theorem at_inst492 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 492)
    (access : s.mem.canWrite (reg s 22+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 123 s] s (inst492 s) := by
  apply wrapperAt e.geometry (size os _) ⟨123,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨123,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 22) 8) from rfl]
  change s.mem.canWrite (s.regs.read 22+8) 8 = true at access
  simp at access
  evaluateScalar inst492
  all_goals try rfl

def inst496 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 22+24),pc := s.pc+4}

theorem at_inst496 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 496) :
    Path engine os.profile a.b [observe a.b.entry 124 s] s (inst496 s) := by
  apply wrapperAt e.geometry (size os _) ⟨124,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨124,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) (.gpr 22) 24 false from rfl]
  evaluateScalar inst496
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst500 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 0+reg s 24),pc := s.pc+4}

theorem at_inst500 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 500) :
    Path engine os.profile a.b [observe a.b.entry 125 s] s (inst500 s) := by
  apply wrapperAt e.geometry (size os _) ⟨125,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨125,by decide⟩ = .addSubShift .W64 .ADD (.gpr 1) (.gpr 0) (.gpr 24) .LSL 0 from rfl]
  evaluateScalar inst500
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst504 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 10),pc := s.pc+4}

theorem at_inst504 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 504) :
    Path engine os.profile a.b [observe a.b.entry 126 s] s (inst504 s) := by
  apply wrapperAt e.geometry (size os _) ⟨126,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨126,by decide⟩ = .logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst504
  all_goals try rfl

def inst524 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+540}

theorem at_inst524 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 524) :
    Path engine os.profile a.b [observe a.b.entry 131 s] s (inst524 s) := by
  apply wrapperAt e.geometry (size os _) ⟨131,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨131,by decide⟩ = .b 540 from rfl]
  evaluateScalar inst524
  all_goals try rfl

end Quic.StreamTell.ARM64
