import Proofs.QuicTPReadARM64IntegerField

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

variable {q : Pending}

set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execLogicalImm,execBitfield,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,extendVal,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, *]))

def limitOp0 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 24) (~~~1#64) true).2,pc := s.pc+4}

theorem limitOpStep0 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 552) :
    Path engine os.profile a.b [observe a.b.entry 138 s] s (limitOp0 s) := by
  apply wrapperAt e.geometry (size os _) ⟨138,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨138,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 24) 1 false from rfl]
  evaluateScalar limitOp0
  all_goals try rfl

def limitOp1 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+12} else {s with pc := s.pc+4}

theorem limitOpStep1 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 556) :
    Path engine os.profile a.b [observe a.b.entry 139 s] s (limitOp1 s) := by
  apply wrapperAt e.geometry (size os _) ⟨139,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨139,by decide⟩ = .bCond .NE 12 from rfl]
  evaluateScalar limitOp1
  all_goals try rfl

def limitOp2 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 24) (~~~3#64) true).2,pc := s.pc+4}

theorem limitOpStep2 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 568) :
    Path engine os.profile a.b [observe a.b.entry 142 s] s (limitOp2 s) := by
  apply wrapperAt e.geometry (size os _) ⟨142,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨142,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 24) 3 false from rfl]
  evaluateScalar limitOp2
  all_goals try rfl

def limitOp3 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem limitOpStep3 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 572) :
    Path engine os.profile a.b [observe a.b.entry 143 s] s (limitOp3 s) := by
  apply wrapperAt e.geometry (size os _) ⟨143,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨143,by decide⟩ = .bCond .NE 20 from rfl]
  evaluateScalar limitOp3
  all_goals try rfl

def limitOp4 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 24) (~~~4#64) true).2,pc := s.pc+4}

theorem limitOpStep4 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 592) :
    Path engine os.profile a.b [observe a.b.entry 148 s] s (limitOp4 s) := by
  apply wrapperAt e.geometry (size os _) ⟨148,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨148,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 24) 4 false from rfl]
  evaluateScalar limitOp4
  all_goals try rfl

def limitOp5 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+12} else {s with pc := s.pc+4}

theorem limitOpStep5 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 596) :
    Path engine os.profile a.b [observe a.b.entry 149 s] s (limitOp5 s) := by
  apply wrapperAt e.geometry (size os _) ⟨149,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨149,by decide⟩ = .bCond .NE 12 from rfl]
  evaluateScalar limitOp5
  all_goals try rfl

def limitOp6 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 24) (~~~5#64) true).2,pc := s.pc+4}

theorem limitOpStep6 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 608) :
    Path engine os.profile a.b [observe a.b.entry 152 s] s (limitOp6 s) := by
  apply wrapperAt e.geometry (size os _) ⟨152,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨152,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 24) 5 false from rfl]
  evaluateScalar limitOp6
  all_goals try rfl

def limitOp7 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+12} else {s with pc := s.pc+4}

theorem limitOpStep7 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 612) :
    Path engine os.profile a.b [observe a.b.entry 153 s] s (limitOp7 s) := by
  apply wrapperAt e.geometry (size os _) ⟨153,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨153,by decide⟩ = .bCond .NE 12 from rfl]
  evaluateScalar limitOp7
  all_goals try rfl

def limitOp8 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 24) (~~~6#64) true).2,pc := s.pc+4}

theorem limitOpStep8 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 624) :
    Path engine os.profile a.b [observe a.b.entry 156 s] s (limitOp8 s) := by
  apply wrapperAt e.geometry (size os _) ⟨156,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨156,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 24) 6 false from rfl]
  evaluateScalar limitOp8
  all_goals try rfl

def limitOp9 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+12} else {s with pc := s.pc+4}

theorem limitOpStep9 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 628) :
    Path engine os.profile a.b [observe a.b.entry 157 s] s (limitOp9 s) := by
  apply wrapperAt e.geometry (size os _) ⟨157,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨157,by decide⟩ = .bCond .NE 12 from rfl]
  evaluateScalar limitOp9
  all_goals try rfl

def limitOp10 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 24) (~~~8#64) true).2,pc := s.pc+4}

theorem limitOpStep10 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 640) :
    Path engine os.profile a.b [observe a.b.entry 160 s] s (limitOp10 s) := by
  apply wrapperAt e.geometry (size os _) ⟨160,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨160,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 24) 8 false from rfl]
  evaluateScalar limitOp10
  all_goals try rfl

def limitOp11 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+24} else {s with pc := s.pc+4}

theorem limitOpStep11 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 644) :
    Path engine os.profile a.b [observe a.b.entry 161 s] s (limitOp11 s) := by
  apply wrapperAt e.geometry (size os _) ⟨161,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨161,by decide⟩ = .bCond .NE 24 from rfl]
  evaluateScalar limitOp11
  all_goals try rfl

def limitOp12 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 24) (~~~9#64) true).2,pc := s.pc+4}

theorem limitOpStep12 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 668) :
    Path engine os.profile a.b [observe a.b.entry 167 s] s (limitOp12 s) := by
  apply wrapperAt e.geometry (size os _) ⟨167,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨167,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 24) 9 false from rfl]
  evaluateScalar limitOp12
  all_goals try rfl

def limitOp13 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem limitOpStep13 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 672) :
    Path engine os.profile a.b [observe a.b.entry 168 s] s (limitOp13 s) := by
  apply wrapperAt e.geometry (size os _) ⟨168,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨168,by decide⟩ = .bCond .NE 20 from rfl]
  evaluateScalar limitOp13
  all_goals try rfl

def limitOp14 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 24) (~~~10#64) true).2,pc := s.pc+4}

theorem limitOpStep14 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 692) :
    Path engine os.profile a.b [observe a.b.entry 173 s] s (limitOp14 s) := by
  apply wrapperAt e.geometry (size os _) ⟨173,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨173,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 24) 10 false from rfl]
  evaluateScalar limitOp14
  all_goals try rfl

def limitOp15 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem limitOpStep15 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 696) :
    Path engine os.profile a.b [observe a.b.entry 174 s] s (limitOp15 s) := by
  apply wrapperAt e.geometry (size os _) ⟨174,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨174,by decide⟩ = .bCond .NE 20 from rfl]
  evaluateScalar limitOp15
  all_goals try rfl

def limitOp16 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 24) (~~~11#64) true).2,pc := s.pc+4}

theorem limitOpStep16 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 716) :
    Path engine os.profile a.b [observe a.b.entry 179 s] s (limitOp16 s) := by
  apply wrapperAt e.geometry (size os _) ⟨179,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨179,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 24) 11 false from rfl]
  evaluateScalar limitOp16
  all_goals try rfl

def limitOp17 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+28} else {s with pc := s.pc+4}

theorem limitOpStep17 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 720) :
    Path engine os.profile a.b [observe a.b.entry 180 s] s (limitOp17 s) := by
  apply wrapperAt e.geometry (size os _) ⟨180,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨180,by decide⟩ = .bCond .NE 28 from rfl]
  evaluateScalar limitOp17
  all_goals try rfl

def limitOp18 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 24) (~~~14#64) true).2,pc := s.pc+4}

theorem limitOpStep18 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 748) :
    Path engine os.profile a.b [observe a.b.entry 187 s] s (limitOp18 s) := by
  apply wrapperAt e.geometry (size os _) ⟨187,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨187,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 24) 14 false from rfl]
  evaluateScalar limitOp18
  all_goals try rfl

def limitOp19 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+316} else {s with pc := s.pc+4}

theorem limitOpStep19 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 752) :
    Path engine os.profile a.b [observe a.b.entry 188 s] s (limitOp19 s) := by
  apply wrapperAt e.geometry (size os _) ⟨188,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨188,by decide⟩ = .bCond .NE 316 from rfl]
  evaluateScalar limitOp19
  all_goals try rfl

end Quic.TPRead.ARM64
