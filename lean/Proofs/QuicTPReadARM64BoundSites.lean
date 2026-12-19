import Proofs.QuicTPReadARM64Store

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

def boundOp0 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 1) (~~~1200#64) true).2,pc := s.pc+4}

theorem boundOpStep0 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 576) :
    Path engine os.profile a.b [observe a.b.entry 144 s] s (boundOp0 s) := by
  apply wrapperAt e.geometry (size os _) ⟨144,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨144,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 1) 1200 false from rfl]
  evaluateScalar boundOp0
  all_goals try rfl

def boundOp1 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+624} else {s with pc := s.pc+4}

theorem boundOpStep1 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 580) :
    Path engine os.profile a.b [observe a.b.entry 145 s] s (boundOp1 s) := by
  apply wrapperAt e.geometry (size os _) ⟨145,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨145,by decide⟩ = .bCond .CC 624 from rfl]
  evaluateScalar boundOp1
  all_goals try rfl

def boundOp2 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 1152921504606846976,pc := s.pc+4}

theorem boundOpStep2 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 648) :
    Path engine os.profile a.b [observe a.b.entry 162 s] s (boundOp2 s) := by
  apply wrapperAt e.geometry (size os _) ⟨162,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨162,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 4096 48 from rfl]
  evaluateScalar boundOp2
  all_goals try rfl

def boundOp3 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 1) (~~~reg s 9) true).2,pc := s.pc+4}

theorem boundOpStep3 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 652) :
    Path engine os.profile a.b [observe a.b.entry 163 s] s (boundOp3 s) := by
  apply wrapperAt e.geometry (size os _) ⟨163,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨163,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 1) (.gpr 9) .LSL 0 from rfl]
  evaluateScalar boundOp3
  all_goals try rfl

def boundOp4 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+548} else {s with pc := s.pc+4}

theorem boundOpStep4 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 656) :
    Path engine os.profile a.b [observe a.b.entry 164 s] s (boundOp4 s) := by
  apply wrapperAt e.geometry (size os _) ⟨164,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨164,by decide⟩ = .bCond .HI 548 from rfl]
  evaluateScalar boundOp4
  all_goals try rfl

def boundOp5 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 1152921504606846976,pc := s.pc+4}

theorem boundOpStep5 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 676) :
    Path engine os.profile a.b [observe a.b.entry 169 s] s (boundOp5 s) := by
  apply wrapperAt e.geometry (size os _) ⟨169,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨169,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 4096 48 from rfl]
  evaluateScalar boundOp5
  all_goals try rfl

def boundOp6 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 1) (~~~reg s 9) true).2,pc := s.pc+4}

theorem boundOpStep6 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 680) :
    Path engine os.profile a.b [observe a.b.entry 170 s] s (boundOp6 s) := by
  apply wrapperAt e.geometry (size os _) ⟨170,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨170,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 1) (.gpr 9) .LSL 0 from rfl]
  evaluateScalar boundOp6
  all_goals try rfl

def boundOp7 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+520} else {s with pc := s.pc+4}

theorem boundOpStep7 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 684) :
    Path engine os.profile a.b [observe a.b.entry 171 s] s (boundOp7 s) := by
  apply wrapperAt e.geometry (size os _) ⟨171,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨171,by decide⟩ = .bCond .HI 520 from rfl]
  evaluateScalar boundOp7
  all_goals try rfl

def boundOp8 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 1) (~~~20#64) true).2,pc := s.pc+4}

theorem boundOpStep8 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 700) :
    Path engine os.profile a.b [observe a.b.entry 175 s] s (boundOp8 s) := by
  apply wrapperAt e.geometry (size os _) ⟨175,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨175,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 1) 20 false from rfl]
  evaluateScalar boundOp8
  all_goals try rfl

def boundOp9 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+500} else {s with pc := s.pc+4}

theorem boundOpStep9 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 704) :
    Path engine os.profile a.b [observe a.b.entry 176 s] s (boundOp9 s) := by
  apply wrapperAt e.geometry (size os _) ⟨176,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨176,by decide⟩ = .bCond .HI 500 from rfl]
  evaluateScalar boundOp9
  all_goals try rfl

def boundOp10 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 1) (~~~16384#64) true).2,pc := s.pc+4}

theorem boundOpStep10 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 724) :
    Path engine os.profile a.b [observe a.b.entry 181 s] s (boundOp10 s) := by
  apply wrapperAt e.geometry (size os _) ⟨181,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨181,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 1) 4 true from rfl]
  evaluateScalar boundOp10
  all_goals try rfl

def boundOp11 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+476} else {s with pc := s.pc+4}

theorem boundOpStep11 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 728) :
    Path engine os.profile a.b [observe a.b.entry 182 s] s (boundOp11 s) := by
  apply wrapperAt e.geometry (size os _) ⟨182,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨182,by decide⟩ = .bCond .CS 476 from rfl]
  evaluateScalar boundOp11
  all_goals try rfl

def boundOp12 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 1) (~~~2#64) true).2,pc := s.pc+4}

theorem boundOpStep12 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 756) :
    Path engine os.profile a.b [observe a.b.entry 189 s] s (boundOp12 s) := by
  apply wrapperAt e.geometry (size os _) ⟨189,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨189,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 1) 2 false from rfl]
  evaluateScalar boundOp12
  all_goals try rfl

def boundOp13 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+444} else {s with pc := s.pc+4}

theorem boundOpStep13 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 760) :
    Path engine os.profile a.b [observe a.b.entry 190 s] s (boundOp13 s) := by
  apply wrapperAt e.geometry (size os _) ⟨190,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨190,by decide⟩ = .bCond .CC 444 from rfl]
  evaluateScalar boundOp13
  all_goals try rfl

def boundOp14 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+380}

theorem boundOpStep14 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 688) :
    Path engine os.profile a.b [observe a.b.entry 172 s] s (boundOp14 s) := by
  apply wrapperAt e.geometry (size os _) ⟨172,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨172,by decide⟩ = .b 380 from rfl]
  evaluateScalar boundOp14
  all_goals try rfl

def boundOp15 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 1000,pc := s.pc+4}

theorem boundOpStep15 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 732) :
    Path engine os.profile a.b [observe a.b.entry 183 s] s (boundOp15 s) := by
  apply wrapperAt e.geometry (size os _) ⟨183,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨183,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 1000 0 from rfl]
  evaluateScalar boundOp15
  all_goals try rfl

def boundOp16 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 1 * reg s 9),pc := s.pc+4}

theorem boundOpStep16 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 736) :
    Path engine os.profile a.b [observe a.b.entry 184 s] s (boundOp16 s) := by
  apply wrapperAt e.geometry (size os _) ⟨184,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨184,by decide⟩ = .dataProc3 .W64 .MADD (.gpr 1) (.gpr 1) (.gpr 9) .xzr from rfl]
  evaluateScalar boundOp16
  all_goals try rfl

end Quic.TPRead.ARM64
