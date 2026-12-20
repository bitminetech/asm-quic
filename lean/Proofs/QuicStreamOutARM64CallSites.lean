import Proofs.QuicStreamOutBranch
import Proofs.QuicStreamOutARM64Prologue

namespace Quic.StreamOut.ARM64

open Arm64
open Quic.Baseline Quic.StreamOut.Registered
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

def inst96 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-66720)}

theorem at_inst96 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 96) :
    Path engine os.profile a.b [observe a.b.entry 24 s] s (inst96 s) := by
  apply wrapperAt e.geometry (size os _) ⟨24,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨24,by decide⟩ = .bl (-66720) from rfl]
  evaluateScalar inst96
  all_goals try rfl

def inst164 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-3572)}

theorem at_inst164 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 164) :
    Path engine os.profile a.b [observe a.b.entry 41 s] s (inst164 s) := by
  apply wrapperAt e.geometry (size os _) ⟨41,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨41,by decide⟩ = .bl (-3572) from rfl]
  evaluateScalar inst164
  all_goals try rfl

def inst204 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-66604)}

theorem at_inst204 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 204) :
    Path engine os.profile a.b [observe a.b.entry 51 s] s (inst204 s) := by
  apply wrapperAt e.geometry (size os _) ⟨51,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨51,by decide⟩ = .bl (-66604) from rfl]
  evaluateScalar inst204
  all_goals try rfl

def inst252 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-66652)}

theorem at_inst252 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 252) :
    Path engine os.profile a.b [observe a.b.entry 63 s] s (inst252 s) := by
  apply wrapperAt e.geometry (size os _) ⟨63,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨63,by decide⟩ = .bl (-66652) from rfl]
  evaluateScalar inst252
  all_goals try rfl

def inst300 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-66700)}

theorem at_inst300 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 300) :
    Path engine os.profile a.b [observe a.b.entry 75 s] s (inst300 s) := by
  apply wrapperAt e.geometry (size os _) ⟨75,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨75,by decide⟩ = .bl (-66700) from rfl]
  evaluateScalar inst300
  all_goals try rfl

def inst364 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(1012)}

theorem at_inst364 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 364) :
    Path engine os.profile a.b [observe a.b.entry 91 s] s (inst364 s) := by
  apply wrapperAt e.geometry (size os _) ⟨91,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨91,by decide⟩ = .bl (1012) from rfl]
  evaluateScalar inst364
  all_goals try rfl

def inst372 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-3620)}

theorem at_inst372 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 372) :
    Path engine os.profile a.b [observe a.b.entry 93 s] s (inst372 s) := by
  apply wrapperAt e.geometry (size os _) ⟨93,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨93,by decide⟩ = .bl (-3620) from rfl]
  evaluateScalar inst372
  all_goals try rfl

def inst428 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-3836)}

theorem at_inst428 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 428) :
    Path engine os.profile a.b [observe a.b.entry 107 s] s (inst428 s) := by
  apply wrapperAt e.geometry (size os _) ⟨107,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨107,by decide⟩ = .bl (-3836) from rfl]
  evaluateScalar inst428
  all_goals try rfl

def inst468 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-66868)}

theorem at_inst468 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 468) :
    Path engine os.profile a.b [observe a.b.entry 117 s] s (inst468 s) := by
  apply wrapperAt e.geometry (size os _) ⟨117,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨117,by decide⟩ = .bl (-66868) from rfl]
  evaluateScalar inst468
  all_goals try rfl

def inst516 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-66916)}

theorem at_inst516 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 516) :
    Path engine os.profile a.b [observe a.b.entry 129 s] s (inst516 s) := by
  apply wrapperAt e.geometry (size os _) ⟨129,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨129,by decide⟩ = .bl (-66916) from rfl]
  evaluateScalar inst516
  all_goals try rfl

def inst580 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(796)}

theorem at_inst580 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 580) :
    Path engine os.profile a.b [observe a.b.entry 145 s] s (inst580 s) := by
  apply wrapperAt e.geometry (size os _) ⟨145,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨145,by decide⟩ = .bl (796) from rfl]
  evaluateScalar inst580
  all_goals try rfl

def inst588 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-3836)}

theorem at_inst588 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 588) :
    Path engine os.profile a.b [observe a.b.entry 147 s] s (inst588 s) := by
  apply wrapperAt e.geometry (size os _) ⟨147,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨147,by decide⟩ = .bl (-3836) from rfl]
  evaluateScalar inst588
  all_goals try rfl

def inst652 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-4060)}

theorem at_inst652 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 652) :
    Path engine os.profile a.b [observe a.b.entry 163 s] s (inst652 s) := by
  apply wrapperAt e.geometry (size os _) ⟨163,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨163,by decide⟩ = .bl (-4060) from rfl]
  evaluateScalar inst652
  all_goals try rfl

def inst692 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-67092)}

theorem at_inst692 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 692) :
    Path engine os.profile a.b [observe a.b.entry 173 s] s (inst692 s) := by
  apply wrapperAt e.geometry (size os _) ⟨173,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨173,by decide⟩ = .bl (-67092) from rfl]
  evaluateScalar inst692
  all_goals try rfl

def inst740 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-67140)}

theorem at_inst740 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 740) :
    Path engine os.profile a.b [observe a.b.entry 185 s] s (inst740 s) := by
  apply wrapperAt e.geometry (size os _) ⟨185,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨185,by decide⟩ = .bl (-67140) from rfl]
  evaluateScalar inst740
  all_goals try rfl

def inst792 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(584)}

theorem at_inst792 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 792) :
    Path engine os.profile a.b [observe a.b.entry 198 s] s (inst792 s) := by
  apply wrapperAt e.geometry (size os _) ⟨198,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨198,by decide⟩ = .bl (584) from rfl]
  evaluateScalar inst792
  all_goals try rfl

def inst800 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-4048)}

theorem at_inst800 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 800) :
    Path engine os.profile a.b [observe a.b.entry 200 s] s (inst800 s) := by
  apply wrapperAt e.geometry (size os _) ⟨200,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨200,by decide⟩ = .bl (-4048) from rfl]
  evaluateScalar inst800
  all_goals try rfl

def inst904 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(-20248)}

theorem at_inst904 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 904) :
    Path engine os.profile a.b [observe a.b.entry 226 s] s (inst904 s) := by
  apply wrapperAt e.geometry (size os _) ⟨226,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨226,by decide⟩ = .bl (-20248) from rfl]
  evaluateScalar inst904
  all_goals try rfl

def inst1132 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+(308)}

theorem at_inst1132 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1132) :
    Path engine os.profile a.b [observe a.b.entry 283 s] s (inst1132 s) := by
  apply wrapperAt e.geometry (size os _) ⟨283,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨283,by decide⟩ = .bl (308) from rfl]
  evaluateScalar inst1132
  all_goals try rfl

end Quic.StreamOut.ARM64
