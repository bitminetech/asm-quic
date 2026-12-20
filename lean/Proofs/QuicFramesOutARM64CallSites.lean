import Proofs.QuicFramesOutBranch
import Proofs.QuicFramesOutARM64Prologue

namespace Quic.FramesOut.ARM64

open Arm64
open Quic.Baseline Quic.FramesOut.Registered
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

def inst164 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(1724)}

theorem at_inst164 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 164) :
    Path engine os.profile a.b [observe a.b.entry 41 s] s (inst164 s) := by
  apply wrapperAt e.geometry (size os _) ⟨41,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨41,by decide⟩ = .bl (1724) from rfl]
  evaluateScalar inst164
  all_goals try rfl

def inst208 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(1008)}

theorem at_inst208 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 208) :
    Path engine os.profile a.b [observe a.b.entry 52 s] s (inst208 s) := by
  apply wrapperAt e.geometry (size os _) ⟨52,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨52,by decide⟩ = .bl (1008) from rfl]
  evaluateScalar inst208
  all_goals try rfl

def inst376 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-63608)}

theorem at_inst376 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 376) :
    Path engine os.profile a.b [observe a.b.entry 94 s] s (inst376 s) := by
  apply wrapperAt e.geometry (size os _) ⟨94,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨94,by decide⟩ = .bl (-63608) from rfl]
  evaluateScalar inst376
  all_goals try rfl

def inst468 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-26436)}

theorem at_inst468 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 468) :
    Path engine os.profile a.b [observe a.b.entry 117 s] s (inst468 s) := by
  apply wrapperAt e.geometry (size os _) ⟨117,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨117,by decide⟩ = .bl (-26436) from rfl]
  evaluateScalar inst468
  all_goals try rfl

def inst516 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-26484)}

theorem at_inst516 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 516) :
    Path engine os.profile a.b [observe a.b.entry 129 s] s (inst516 s) := by
  apply wrapperAt e.geometry (size os _) ⟨129,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨129,by decide⟩ = .bl (-26484) from rfl]
  evaluateScalar inst516
  all_goals try rfl

def inst608 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-848)}

theorem at_inst608 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 608) :
    Path engine os.profile a.b [observe a.b.entry 152 s] s (inst608 s) := by
  apply wrapperAt e.geometry (size os _) ⟨152,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨152,by decide⟩ = .bl (-848) from rfl]
  evaluateScalar inst608
  all_goals try rfl

def inst700 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-63932)}

theorem at_inst700 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 700) :
    Path engine os.profile a.b [observe a.b.entry 175 s] s (inst700 s) := by
  apply wrapperAt e.geometry (size os _) ⟨175,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨175,by decide⟩ = .bl (-63932) from rfl]
  evaluateScalar inst700
  all_goals try rfl

def inst768 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-63872)}

theorem at_inst768 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 768) :
    Path engine os.profile a.b [observe a.b.entry 192 s] s (inst768 s) := by
  apply wrapperAt e.geometry (size os _) ⟨192,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨192,by decide⟩ = .bl (-63872) from rfl]
  evaluateScalar inst768
  all_goals try rfl

def inst844 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-66236)}

theorem at_inst844 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 844) :
    Path engine os.profile a.b [observe a.b.entry 211 s] s (inst844 s) := by
  apply wrapperAt e.geometry (size os _) ⟨211,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨211,by decide⟩ = .bl (-66236) from rfl]
  evaluateScalar inst844
  all_goals try rfl

def inst940 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-988)}

theorem at_inst940 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 940) :
    Path engine os.profile a.b [observe a.b.entry 235 s] s (inst940 s) := by
  apply wrapperAt e.geometry (size os _) ⟨235,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨235,by decide⟩ = .bl (-988) from rfl]
  evaluateScalar inst940
  all_goals try rfl

def inst948 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-1028)}

theorem at_inst948 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 948) :
    Path engine os.profile a.b [observe a.b.entry 237 s] s (inst948 s) := by
  apply wrapperAt e.geometry (size os _) ⟨237,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨237,by decide⟩ = .bl (-1028) from rfl]
  evaluateScalar inst948
  all_goals try rfl

def inst1016 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(1160)}

theorem at_inst1016 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1016) :
    Path engine os.profile a.b [observe a.b.entry 254 s] s (inst1016 s) := by
  apply wrapperAt e.geometry (size os _) ⟨254,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨254,by decide⟩ = .bl (1160) from rfl]
  evaluateScalar inst1016
  all_goals try rfl

def inst1108 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-1348)}

theorem at_inst1108 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1108) :
    Path engine os.profile a.b [observe a.b.entry 277 s] s (inst1108 s) := by
  apply wrapperAt e.geometry (size os _) ⟨277,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨277,by decide⟩ = .bl (-1348) from rfl]
  evaluateScalar inst1108
  all_goals try rfl

def inst1132 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-1212)}

theorem at_inst1132 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1132) :
    Path engine os.profile a.b [observe a.b.entry 283 s] s (inst1132 s) := by
  apply wrapperAt e.geometry (size os _) ⟨283,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨283,by decide⟩ = .bl (-1212) from rfl]
  evaluateScalar inst1132
  all_goals try rfl

end Quic.FramesOut.ARM64
