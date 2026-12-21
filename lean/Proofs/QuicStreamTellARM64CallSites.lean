import Proofs.QuicStreamTellBranch
import Proofs.QuicStreamTellARM64Prologue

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

def inst112 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-49760)}

theorem at_inst112 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 112) :
    Path engine os.profile a.b [observe a.b.entry 28 s] s (inst112 s) := by
  apply wrapperAt e.geometry (size os _) ⟨28,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨28,by decide⟩ = .bl (-49760) from rfl]
  evaluateScalar inst112
  all_goals try rfl

def inst156 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-49916)}

theorem at_inst156 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 156) :
    Path engine os.profile a.b [observe a.b.entry 39 s] s (inst156 s) := by
  apply wrapperAt e.geometry (size os _) ⟨39,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨39,by decide⟩ = .bl (-49916) from rfl]
  evaluateScalar inst156
  all_goals try rfl

def inst188 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-49356)}

theorem at_inst188 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 188) :
    Path engine os.profile a.b [observe a.b.entry 47 s] s (inst188 s) := by
  apply wrapperAt e.geometry (size os _) ⟨47,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨47,by decide⟩ = .bl (-49356) from rfl]
  evaluateScalar inst188
  all_goals try rfl

def inst204 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-49484)}

theorem at_inst204 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 204) :
    Path engine os.profile a.b [observe a.b.entry 51 s] s (inst204 s) := by
  apply wrapperAt e.geometry (size os _) ⟨51,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨51,by decide⟩ = .bl (-49484) from rfl]
  evaluateScalar inst204
  all_goals try rfl

def inst280 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-49928)}

theorem at_inst280 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 280) :
    Path engine os.profile a.b [observe a.b.entry 70 s] s (inst280 s) := by
  apply wrapperAt e.geometry (size os _) ⟨70,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨70,by decide⟩ = .bl (-49928) from rfl]
  evaluateScalar inst280
  all_goals try rfl

def inst348 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-50108)}

theorem at_inst348 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 348) :
    Path engine os.profile a.b [observe a.b.entry 87 s] s (inst348 s) := by
  apply wrapperAt e.geometry (size os _) ⟨87,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨87,by decide⟩ = .bl (-50108) from rfl]
  evaluateScalar inst348
  all_goals try rfl

def inst380 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-49548)}

theorem at_inst380 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 380) :
    Path engine os.profile a.b [observe a.b.entry 95 s] s (inst380 s) := by
  apply wrapperAt e.geometry (size os _) ⟨95,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨95,by decide⟩ = .bl (-49548) from rfl]
  evaluateScalar inst380
  all_goals try rfl

def inst404 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-51284)}

theorem at_inst404 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 404) :
    Path engine os.profile a.b [observe a.b.entry 101 s] s (inst404 s) := by
  apply wrapperAt e.geometry (size os _) ⟨101,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨101,by decide⟩ = .bl (-51284) from rfl]
  evaluateScalar inst404
  all_goals try rfl

def inst468 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-50916)}

theorem at_inst468 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 468) :
    Path engine os.profile a.b [observe a.b.entry 117 s] s (inst468 s) := by
  apply wrapperAt e.geometry (size os _) ⟨117,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨117,by decide⟩ = .bl (-50916) from rfl]
  evaluateScalar inst468
  all_goals try rfl

def inst572 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-50220)}

theorem at_inst572 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 572) :
    Path engine os.profile a.b [observe a.b.entry 143 s] s (inst572 s) := by
  apply wrapperAt e.geometry (size os _) ⟨143,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨143,by decide⟩ = .bl (-50220) from rfl]
  evaluateScalar inst572
  all_goals try rfl

def inst616 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-50376)}

theorem at_inst616 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 616) :
    Path engine os.profile a.b [observe a.b.entry 154 s] s (inst616 s) := by
  apply wrapperAt e.geometry (size os _) ⟨154,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨154,by decide⟩ = .bl (-50376) from rfl]
  evaluateScalar inst616
  all_goals try rfl

def inst648 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-49816)}

theorem at_inst648 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 648) :
    Path engine os.profile a.b [observe a.b.entry 162 s] s (inst648 s) := by
  apply wrapperAt e.geometry (size os _) ⟨162,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨162,by decide⟩ = .bl (-49816) from rfl]
  evaluateScalar inst648
  all_goals try rfl

def inst692 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-50340)}

theorem at_inst692 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 692) :
    Path engine os.profile a.b [observe a.b.entry 173 s] s (inst692 s) := by
  apply wrapperAt e.geometry (size os _) ⟨173,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨173,by decide⟩ = .bl (-50340) from rfl]
  evaluateScalar inst692
  all_goals try rfl

def inst736 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-50496)}

theorem at_inst736 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 736) :
    Path engine os.profile a.b [observe a.b.entry 184 s] s (inst736 s) := by
  apply wrapperAt e.geometry (size os _) ⟨184,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨184,by decide⟩ = .bl (-50496) from rfl]
  evaluateScalar inst736
  all_goals try rfl

def inst768 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-49936)}

theorem at_inst768 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 768) :
    Path engine os.profile a.b [observe a.b.entry 192 s] s (inst768 s) := by
  apply wrapperAt e.geometry (size os _) ⟨192,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨192,by decide⟩ = .bl (-49936) from rfl]
  evaluateScalar inst768
  all_goals try rfl

def inst824 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-50472)}

theorem at_inst824 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 824) :
    Path engine os.profile a.b [observe a.b.entry 206 s] s (inst824 s) := by
  apply wrapperAt e.geometry (size os _) ⟨206,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨206,by decide⟩ = .bl (-50472) from rfl]
  evaluateScalar inst824
  all_goals try rfl

def inst868 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-50628)}

theorem at_inst868 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 868) :
    Path engine os.profile a.b [observe a.b.entry 217 s] s (inst868 s) := by
  apply wrapperAt e.geometry (size os _) ⟨217,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨217,by decide⟩ = .bl (-50628) from rfl]
  evaluateScalar inst868
  all_goals try rfl

def inst900 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-50068)}

theorem at_inst900 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 900) :
    Path engine os.profile a.b [observe a.b.entry 225 s] s (inst900 s) := by
  apply wrapperAt e.geometry (size os _) ⟨225,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨225,by decide⟩ = .bl (-50068) from rfl]
  evaluateScalar inst900
  all_goals try rfl

def inst936 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(232)}

theorem at_inst936 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 936) :
    Path engine os.profile a.b [observe a.b.entry 234 s] s (inst936 s) := by
  apply wrapperAt e.geometry (size os _) ⟨234,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨234,by decide⟩ = .bl (232) from rfl]
  evaluateScalar inst936
  all_goals try rfl

def inst1052 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-5308)}

theorem at_inst1052 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1052) :
    Path engine os.profile a.b [observe a.b.entry 263 s] s (inst1052 s) := by
  apply wrapperAt e.geometry (size os _) ⟨263,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨263,by decide⟩ = .bl (-5308) from rfl]
  evaluateScalar inst1052
  all_goals try rfl

end Quic.StreamTell.ARM64
