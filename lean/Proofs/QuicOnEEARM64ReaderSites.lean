import Proofs.QuicOnEEARM64LoopAt

namespace Quic.OnEE.ARM64

open Arm64
open Quic.Baseline Quic.OnEE.Registered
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

def inst468 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 26),pc := s.pc+4}

theorem at_inst468 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 468) :
    Path engine os.profile a.b [observe a.b.entry 117 s] s (inst468 s) := by
  apply wrapperAt e.geometry (size os _) ⟨117,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨117,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 26) .LSL 0 from rfl]
  evaluateScalar inst468
  all_goals try rfl

def inst472 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 20),pc := s.pc+4}

theorem at_inst472 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 472) :
    Path engine os.profile a.b [observe a.b.entry 118 s] s (inst472 s) := by
  apply wrapperAt e.geometry (size os _) ⟨118,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨118,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 20) .LSL 0 from rfl]
  evaluateScalar inst472
  all_goals try rfl

def inst476 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-4780)}

theorem at_inst476 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 476) :
    Path engine os.profile a.b [observe a.b.entry 119 s] s (inst476 s) := by
  apply wrapperAt e.geometry (size os _) ⟨119,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨119,by decide⟩ = .bl (-4780) from rfl]
  evaluateScalar inst476
  all_goals try rfl

def inst480 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+24}

theorem at_inst480 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 480) :
    Path engine os.profile a.b [observe a.b.entry 120 s] s (inst480 s) := by
  apply wrapperAt e.geometry (size os _) ⟨120,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨120,by decide⟩ = .b 24 from rfl]
  evaluateScalar inst480
  all_goals try rfl

end Quic.OnEE.ARM64
