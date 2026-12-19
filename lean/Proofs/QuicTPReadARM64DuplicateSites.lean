import Proofs.QuicTPReadARM64Extensions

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

def duplicateOp0 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 1,pc := s.pc+4}

theorem duplicateOpStep0 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 364) :
    Path engine os.profile a.b [observe a.b.entry 91 s] s (duplicateOp0 s) := by
  apply wrapperAt e.geometry (size os _) ⟨91,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨91,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 1 0 from rfl]
  evaluateScalar duplicateOp0
  all_goals try rfl

def duplicateOp1 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9 <<< ((reg s 24).toNat % 64)),pc := s.pc+4}

theorem duplicateOpStep1 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 368) :
    Path engine os.profile a.b [observe a.b.entry 92 s] s (duplicateOp1 s) := by
  apply wrapperAt e.geometry (size os _) ⟨92,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨92,by decide⟩ = .dataProc2 .W64 .LSLV (.gpr 9) (.gpr 9) (.gpr 24) from rfl]
  evaluateScalar duplicateOp1
  all_goals try rfl

def duplicateOp2 (s : Arm64.State) : Arm64.State :=
  {s with pstate := {n := (reg s 23 &&& reg s 9).msb,z := ((reg s 23 &&& reg s 9) == 0),c := false,v := false},pc := s.pc+4}

theorem duplicateOpStep2 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 372) :
    Path engine os.profile a.b [observe a.b.entry 93 s] s (duplicateOp2 s) := by
  apply wrapperAt e.geometry (size os _) ⟨93,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨93,by decide⟩ = .logicalShift .W64 .ANDS .xzr (.gpr 23) (.gpr 9) .LSL 0 from rfl]
  evaluateScalar duplicateOp2
  all_goals try rfl

def duplicateOp3 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+828} else {s with pc := s.pc+4}

theorem duplicateOpStep3 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 376) :
    Path engine os.profile a.b [observe a.b.entry 94 s] s (duplicateOp3 s) := by
  apply wrapperAt e.geometry (size os _) ⟨94,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨94,by decide⟩ = .bCond .NE 828 from rfl]
  evaluateScalar duplicateOp3
  all_goals try rfl

def duplicateOp4 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 23 (reg s 23 ||| reg s 9),pc := s.pc+4}

theorem duplicateOpStep4 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 380) :
    Path engine os.profile a.b [observe a.b.entry 95 s] s (duplicateOp4 s) := by
  apply wrapperAt e.geometry (size os _) ⟨95,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨95,by decide⟩ = .logicalShift .W64 .ORR (.gpr 23) (.gpr 23) (.gpr 9) .LSL 0 from rfl]
  evaluateScalar duplicateOp4
  all_goals try rfl

end Quic.TPRead.ARM64
