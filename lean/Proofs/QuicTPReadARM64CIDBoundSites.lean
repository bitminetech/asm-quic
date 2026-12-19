import Proofs.QuicTPReadARM64Role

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

def cidOp0 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 25) (~~~20#64) true).2,pc := s.pc+4}

theorem cidOpStep0 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 780) :
    Path engine os.profile a.b [observe a.b.entry 195 s] s (cidOp0 s) := by
  apply wrapperAt e.geometry (size os _) ⟨195,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨195,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 25) 20 false from rfl]
  evaluateScalar cidOp0
  all_goals try rfl

def cidOp1 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+420} else {s with pc := s.pc+4}

theorem cidOpStep1 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 784) :
    Path engine os.profile a.b [observe a.b.entry 196 s] s (cidOp1 s) := by
  apply wrapperAt e.geometry (size os _) ⟨196,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨196,by decide⟩ = .bCond .HI 420 from rfl]
  evaluateScalar cidOp1
  all_goals try rfl

def cidOp2 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 25) (~~~20#64) true).2,pc := s.pc+4}

theorem cidOpStep2 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 900) :
    Path engine os.profile a.b [observe a.b.entry 225 s] s (cidOp2 s) := by
  apply wrapperAt e.geometry (size os _) ⟨225,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨225,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 25) 20 false from rfl]
  evaluateScalar cidOp2
  all_goals try rfl

def cidOp3 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+300} else {s with pc := s.pc+4}

theorem cidOpStep3 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 904) :
    Path engine os.profile a.b [observe a.b.entry 226 s] s (cidOp3 s) := by
  apply wrapperAt e.geometry (size os _) ⟨226,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨226,by decide⟩ = .bCond .HI 300 from rfl]
  evaluateScalar cidOp3
  all_goals try rfl

def cidOp4 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 25) (~~~20#64) true).2,pc := s.pc+4}

theorem cidOpStep4 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 988) :
    Path engine os.profile a.b [observe a.b.entry 247 s] s (cidOp4 s) := by
  apply wrapperAt e.geometry (size os _) ⟨247,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨247,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 25) 20 false from rfl]
  evaluateScalar cidOp4
  all_goals try rfl

def cidOp5 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+212} else {s with pc := s.pc+4}

theorem cidOpStep5 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 992) :
    Path engine os.profile a.b [observe a.b.entry 248 s] s (cidOp5 s) := by
  apply wrapperAt e.geometry (size os _) ⟨248,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨248,by decide⟩ = .bCond .HI 212 from rfl]
  evaluateScalar cidOp5
  all_goals try rfl

end Quic.TPRead.ARM64
