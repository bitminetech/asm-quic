import Proofs.QuicOnEEARM64SafeField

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

def inst140 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 21),pc := s.pc+4}

theorem at_inst140 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 140) :
    Path engine os.profile a.b [observe a.b.entry 35 s] s (inst140 s) := by
  apply wrapperAt e.geometry (size os _) ⟨35,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨35,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 21) .LSL 0 from rfl]
  evaluateScalar inst140
  all_goals try rfl

def inst144 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 22),pc := s.pc+4}

theorem at_inst144 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 144) :
    Path engine os.profile a.b [observe a.b.entry 36 s] s (inst144 s) := by
  apply wrapperAt e.geometry (size os _) ⟨36,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨36,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 22) .LSL 0 from rfl]
  evaluateScalar inst144
  all_goals try rfl

def inst224 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 24 (reg s 1),pc := s.pc+4}

theorem at_inst224 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 224) :
    Path engine os.profile a.b [observe a.b.entry 56 s] s (inst224 s) := by
  apply wrapperAt e.geometry (size os _) ⟨56,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨56,by decide⟩ = .logicalShift .W64 .ORR (.gpr 24) .xzr (.gpr 1) .LSL 0 from rfl]
  evaluateScalar inst224
  all_goals try rfl

def inst228 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 22),pc := s.pc+4}

theorem at_inst228 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 228) :
    Path engine os.profile a.b [observe a.b.entry 57 s] s (inst228 s) := by
  apply wrapperAt e.geometry (size os _) ⟨57,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨57,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 22) .LSL 0 from rfl]
  evaluateScalar inst228
  all_goals try rfl

end Quic.OnEE.ARM64
