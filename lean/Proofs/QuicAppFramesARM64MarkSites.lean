import Proofs.QuicAppFramesARM64Admission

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

def inst180 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 23+40),pc := s.pc+4}

theorem at_inst180 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 180) :
    Path engine os.profile a.b [observe a.b.entry 45 s] s (inst180 s) := by
  apply wrapperAt e.geometry (size os _) ⟨45,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨45,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) (.gpr 23) 40 false from rfl]
  evaluateScalar inst180
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst280 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 23+40),pc := s.pc+4}

theorem at_inst280 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 280) :
    Path engine os.profile a.b [observe a.b.entry 70 s] s (inst280 s) := by
  apply wrapperAt e.geometry (size os _) ⟨70,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨70,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) (.gpr 23) 40 false from rfl]
  evaluateScalar inst280
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst436 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 23+40),pc := s.pc+4}

theorem at_inst436 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 436) :
    Path engine os.profile a.b [observe a.b.entry 109 s] s (inst436 s) := by
  apply wrapperAt e.geometry (size os _) ⟨109,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨109,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) (.gpr 23) 40 false from rfl]
  evaluateScalar inst436
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst596 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 23+40),pc := s.pc+4}

theorem at_inst596 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 596) :
    Path engine os.profile a.b [observe a.b.entry 149 s] s (inst596 s) := by
  apply wrapperAt e.geometry (size os _) ⟨149,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨149,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) (.gpr 23) 40 false from rfl]
  evaluateScalar inst596
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst756 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 23+40),pc := s.pc+4}

theorem at_inst756 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 756) :
    Path engine os.profile a.b [observe a.b.entry 189 s] s (inst756 s) := by
  apply wrapperAt e.geometry (size os _) ⟨189,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨189,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) (.gpr 23) 40 false from rfl]
  evaluateScalar inst756
  all_goals try rfl
  all_goals rw [BitVec.add_comm]


end Quic.AppFrames.ARM64
