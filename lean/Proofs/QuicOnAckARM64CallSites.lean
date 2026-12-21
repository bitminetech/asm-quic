import Proofs.QuicOnAckBranch
import Proofs.QuicOnAckARM64SaveFrame

namespace Quic.OnAck.ARM64

open Arm64
open Quic.Baseline Quic.OnAck.Registered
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

def inst88 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-3832)}

theorem at_inst88 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 88) :
    Path engine os.profile a.b [observe a.b.entry 22 s] s (inst88 s) := by
  apply wrapperAt e.geometry (size os _) ⟨22,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨22,by decide⟩ = .bl (-3832) from rfl]
  evaluateScalar inst88
  all_goals try rfl

def inst356 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-2004)}

theorem at_inst356 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 356) :
    Path engine os.profile a.b [observe a.b.entry 89 s] s (inst356 s) := by
  apply wrapperAt e.geometry (size os _) ⟨89,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨89,by decide⟩ = .bl (-2004) from rfl]
  evaluateScalar inst356
  all_goals try rfl

def inst528 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-1776)}

theorem at_inst528 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 528) :
    Path engine os.profile a.b [observe a.b.entry 132 s] s (inst528 s) := by
  apply wrapperAt e.geometry (size os _) ⟨132,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨132,by decide⟩ = .bl (-1776) from rfl]
  evaluateScalar inst528
  all_goals try rfl

def inst612 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(268)}

theorem at_inst612 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 612) :
    Path engine os.profile a.b [observe a.b.entry 153 s] s (inst612 s) := by
  apply wrapperAt e.geometry (size os _) ⟨153,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨153,by decide⟩ = .bl (268) from rfl]
  evaluateScalar inst612
  all_goals try rfl

def inst636 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(436)}

theorem at_inst636 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 636) :
    Path engine os.profile a.b [observe a.b.entry 159 s] s (inst636 s) := by
  apply wrapperAt e.geometry (size os _) ⟨159,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨159,by decide⟩ = .bl (436) from rfl]
  evaluateScalar inst636
  all_goals try rfl

def inst676 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-2324)}

theorem at_inst676 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 676) :
    Path engine os.profile a.b [observe a.b.entry 169 s] s (inst676 s) := by
  apply wrapperAt e.geometry (size os _) ⟨169,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨169,by decide⟩ = .bl (-2324) from rfl]
  evaluateScalar inst676
  all_goals try rfl

def inst740 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(956)}

theorem at_inst740 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 740) :
    Path engine os.profile a.b [observe a.b.entry 185 s] s (inst740 s) := by
  apply wrapperAt e.geometry (size os _) ⟨185,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨185,by decide⟩ = .bl (956) from rfl]
  evaluateScalar inst740
  all_goals try rfl

def inst760 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-1768)}

theorem at_inst760 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 760) :
    Path engine os.profile a.b [observe a.b.entry 190 s] s (inst760 s) := by
  apply wrapperAt e.geometry (size os _) ⟨190,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨190,by decide⟩ = .bl (-1768) from rfl]
  evaluateScalar inst760
  all_goals try rfl

def inst796 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-4540)}

theorem at_inst796 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 796) :
    Path engine os.profile a.b [observe a.b.entry 199 s] s (inst796 s) := by
  apply wrapperAt e.geometry (size os _) ⟨199,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨199,by decide⟩ = .bl (-4540) from rfl]
  evaluateScalar inst796
  all_goals try rfl

def inst832 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(1088)}

theorem at_inst832 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 832) :
    Path engine os.profile a.b [observe a.b.entry 208 s] s (inst832 s) := by
  apply wrapperAt e.geometry (size os _) ⟨208,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨208,by decide⟩ = .bl (1088) from rfl]
  evaluateScalar inst832
  all_goals try rfl

end Quic.OnAck.ARM64
