import Proofs.QuicTPReadARM64FirstField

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

def payloadOp0 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 0),pc := s.pc+4}

theorem payloadOpStep0 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 348) :
    Path engine os.profile a.b [observe a.b.entry 87 s] s (payloadOp0 s) := by
  apply wrapperAt e.geometry (size os _) ⟨87,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨87,by decide⟩ = .logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 0) .LSL 0 from rfl]
  evaluateScalar payloadOp0
  all_goals try rfl

def payloadOp1 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 26 (reg s 25 + reg s 21),pc := s.pc+4}

theorem payloadOpStep1 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 352) :
    Path engine os.profile a.b [observe a.b.entry 88 s] s (payloadOp1 s) := by
  apply wrapperAt e.geometry (size os _) ⟨88,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨88,by decide⟩ = .addSubShift .W64 .ADD (.gpr 26) (.gpr 21) (.gpr 25) .LSL 0 from rfl]
  evaluateScalar payloadOp1
  all_goals try rfl

def payloadOp2 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 24) (~~~16#64) true).2,pc := s.pc+4}

theorem payloadOpStep2 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 356) :
    Path engine os.profile a.b [observe a.b.entry 89 s] s (payloadOp2 s) := by
  apply wrapperAt e.geometry (size os _) ⟨89,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨89,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 24) 16 false from rfl]
  evaluateScalar payloadOp2
  all_goals try rfl

def payloadOp3 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+708} else {s with pc := s.pc+4}

theorem payloadOpStep3 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 360) :
    Path engine os.profile a.b [observe a.b.entry 90 s] s (payloadOp3 s) := by
  apply wrapperAt e.geometry (size os _) ⟨90,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨90,by decide⟩ = .bCond .HI 708 from rfl]
  evaluateScalar payloadOp3
  all_goals try rfl

def payloadOp4 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 26),pc := s.pc+4}

theorem payloadOpStep4 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1068) :
    Path engine os.profile a.b [observe a.b.entry 267 s] s (payloadOp4 s) := by
  apply wrapperAt e.geometry (size os _) ⟨267,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨267,by decide⟩ = .logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 26) .LSL 0 from rfl]
  evaluateScalar payloadOp4
  all_goals try rfl

def payloadOp5 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+(-980)}

theorem payloadOpStep5 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1072) :
    Path engine os.profile a.b [observe a.b.entry 268 s] s (payloadOp5 s) := by
  apply wrapperAt e.geometry (size os _) ⟨268,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨268,by decide⟩ = .b (-980) from rfl]
  evaluateScalar payloadOp5
  all_goals try rfl

end Quic.TPRead.ARM64
