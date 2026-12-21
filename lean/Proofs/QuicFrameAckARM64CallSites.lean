import Proofs.QuicFrameAckBranch
import Proofs.QuicFrameAckARM64SaveFrame

namespace Quic.FrameAck.ARM64

open Arm64
open Quic.Baseline Quic.FrameAck.Registered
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

def inst80 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-352)}

theorem at_inst80 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 80) :
    Path engine os.profile a.b [observe a.b.entry 20 s] s (inst80 s) := by
  apply wrapperAt e.geometry (size os _) ⟨20,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨20,by decide⟩ = .bl (-352) from rfl]
  evaluateScalar inst80
  all_goals try rfl

def inst116 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-20532)}

theorem at_inst116 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 116) :
    Path engine os.profile a.b [observe a.b.entry 29 s] s (inst116 s) := by
  apply wrapperAt e.geometry (size os _) ⟨29,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨29,by decide⟩ = .bl (-20532) from rfl]
  evaluateScalar inst116
  all_goals try rfl

def inst256 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-57776)}

theorem at_inst256 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 256) :
    Path engine os.profile a.b [observe a.b.entry 64 s] s (inst256 s) := by
  apply wrapperAt e.geometry (size os _) ⟨64,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨64,by decide⟩ = .bl (-57776) from rfl]
  evaluateScalar inst256
  all_goals try rfl

def inst404 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-916)}

theorem at_inst404 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 404) :
    Path engine os.profile a.b [observe a.b.entry 101 s] s (inst404 s) := by
  apply wrapperAt e.geometry (size os _) ⟨101,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨101,by decide⟩ = .bl (-916) from rfl]
  evaluateScalar inst404
  all_goals try rfl

def inst532 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-804)}

theorem at_inst532 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 532) :
    Path engine os.profile a.b [observe a.b.entry 133 s] s (inst532 s) := by
  apply wrapperAt e.geometry (size os _) ⟨133,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨133,by decide⟩ = .bl (-804) from rfl]
  evaluateScalar inst532
  all_goals try rfl

def inst580 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-17252)}

theorem at_inst580 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 580) :
    Path engine os.profile a.b [observe a.b.entry 145 s] s (inst580 s) := by
  apply wrapperAt e.geometry (size os _) ⟨145,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨145,by decide⟩ = .bl (-17252) from rfl]
  evaluateScalar inst580
  all_goals try rfl

end Quic.FrameAck.ARM64
