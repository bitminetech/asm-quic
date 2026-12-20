import Proofs.QuicOnClientHelloInnerField
import Proofs.QuicOnClientHelloARM64Parameters

namespace Quic.OnClientHello.ARM64.Inner

open Arm64
open Quic.Baseline Quic.OnClientHello.Registered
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

private theorem difference (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
  rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64), BitVec.add_comm (~~~y) x, BitVec.add_assoc]

def guardIndex : InnerField → Nat
  | .version => 250
  | .groups => 274
  | .group => 299
  | .shares => 326
  | .shareGroup => 351
  | .shareLength => 373

def guardOffset (k : InnerField) := 4 * guardIndex k

def backwardsDisp : InnerField → Address
  | .version => 968
  | .groups => 872
  | .group => 772
  | .shares => 664
  | .shareGroup => 564
  | .shareLength => 476

def shortDisp : InnerField → Address
  | .version => 960
  | .groups => 864
  | .group => 764
  | .shares => 656
  | .shareGroup => 556
  | .shareLength => 468

theorem boundStep0Decode (k : InnerField) :
    instruction ⟨guardIndex k + 0,by cases k <;> decide⟩ = .addSubShift .W64 .SUBS (.gpr 2) (.gpr 1) (.gpr 0) .LSL 0 := by
  cases k <;> rfl

def boundStep0 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 1 - reg s 0),pstate := (AddWithCarry64 (reg s 1) (~~~reg s 0) true).2,pc := s.pc+4}

theorem at_boundStep0 (k : InnerField) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (guardOffset k + 0)) :
    Path engine os.profile a.b [observe a.b.entry (guardIndex k + 0) s] s (boundStep0 s) := by
  have pos : guardOffset k + 0 = 4 * (guardIndex k + 0) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨guardIndex k + 0,by cases k <;> decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [boundStep0Decode k]
  evaluateScalar boundStep0
  all_goals try rw [difference]
  all_goals try rfl

theorem boundStep4Decode (k : InnerField) :
    instruction ⟨guardIndex k + 1,by cases k <;> decide⟩ = .bCond .CC (backwardsDisp k) := by
  cases k <;> rfl

def boundStep4 (k : InnerField) (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+(backwardsDisp k)} else {s with pc := s.pc+4}

theorem at_boundStep4 (k : InnerField) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (guardOffset k + 4)) :
    Path engine os.profile a.b [observe a.b.entry (guardIndex k + 1) s] s (boundStep4 k s) := by
  have pos : guardOffset k + 4 = 4 * (guardIndex k + 1) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨guardIndex k + 1,by cases k <;> decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [boundStep4Decode k]
  evaluateScalar boundStep4
  all_goals try rfl

theorem boundStep8Decode (k : InnerField) :
    instruction ⟨guardIndex k + 2,by cases k <;> decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 2) 2 false := by
  cases k <;> rfl

def boundStep8 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 2) (~~~2#64) true).2,pc := s.pc+4}

theorem at_boundStep8 (k : InnerField) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (guardOffset k + 8)) :
    Path engine os.profile a.b [observe a.b.entry (guardIndex k + 2) s] s (boundStep8 s) := by
  have pos : guardOffset k + 8 = 4 * (guardIndex k + 2) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨guardIndex k + 2,by cases k <;> decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [boundStep8Decode k]
  evaluateScalar boundStep8
  all_goals try rfl

theorem boundStep12Decode (k : InnerField) :
    instruction ⟨guardIndex k + 3,by cases k <;> decide⟩ = .bCond .CC (shortDisp k) := by
  cases k <;> rfl

def boundStep12 (k : InnerField) (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+(shortDisp k)} else {s with pc := s.pc+4}

theorem at_boundStep12 (k : InnerField) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (guardOffset k + 12)) :
    Path engine os.profile a.b [observe a.b.entry (guardIndex k + 3) s] s (boundStep12 k s) := by
  have pos : guardOffset k + 12 = 4 * (guardIndex k + 3) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨guardIndex k + 3,by cases k <;> decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [boundStep12Decode k]
  evaluateScalar boundStep12
  all_goals try rfl

end Quic.OnClientHello.ARM64.Inner
