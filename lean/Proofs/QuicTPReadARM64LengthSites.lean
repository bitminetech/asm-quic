import Proofs.QuicTPReadARM64Header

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

def lengthOp0 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+4}

theorem lengthOpStep0 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 328) (nz : reg s 0 ≠ 0) :
    Path engine os.profile a.b [observe a.b.entry 82 s] s (lengthOp0 s) := by
  apply wrapperAt e.geometry (size os _) ⟨82,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨82,by decide⟩ = .cbz .W64 false (.gpr 0) 876 from rfl]
  change s.regs.read 0#5 ≠ 0#64 at nz
  evaluateScalar lengthOp0
  all_goals try rfl

def lengthOp1 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 25 (reg s 1),pc := s.pc+4}

theorem lengthOpStep1 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 332) :
    Path engine os.profile a.b [observe a.b.entry 83 s] s (lengthOp1 s) := by
  apply wrapperAt e.geometry (size os _) ⟨83,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨83,by decide⟩ = .logicalShift .W64 .ORR (.gpr 25) .xzr (.gpr 1) .LSL 0 from rfl]
  evaluateScalar lengthOp1
  all_goals try rfl

def lengthOp2 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 22 - reg s 0),pc := s.pc+4}

theorem lengthOpStep2 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 336) :
    Path engine os.profile a.b [observe a.b.entry 84 s] s (lengthOp2 s) := by
  apply wrapperAt e.geometry (size os _) ⟨84,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨84,by decide⟩ = .addSubShift .W64 .SUB (.gpr 9) (.gpr 22) (.gpr 0) .LSL 0 from rfl]
  evaluateScalar lengthOp2
  rw [BitVec.neg_eq_not_add,← BitVec.add_assoc,BitVec.add_comm 1#64,BitVec.add_comm]

def lengthOp3 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 25) (~~~reg s 9) true).2,pc := s.pc+4}

theorem lengthOpStep3 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 340) :
    Path engine os.profile a.b [observe a.b.entry 85 s] s (lengthOp3 s) := by
  apply wrapperAt e.geometry (size os _) ⟨85,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨85,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 25) (.gpr 9) .LSL 0 from rfl]
  evaluateScalar lengthOp3
  all_goals try rfl

def lengthOp4 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+860} else {s with pc := s.pc+4}

theorem lengthOpStep4 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 344) :
    Path engine os.profile a.b [observe a.b.entry 86 s] s (lengthOp4 s) := by
  apply wrapperAt e.geometry (size os _) ⟨86,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨86,by decide⟩ = .bCond .HI 860 from rfl]
  evaluateScalar lengthOp4
  all_goals try rfl

end Quic.TPRead.ARM64
