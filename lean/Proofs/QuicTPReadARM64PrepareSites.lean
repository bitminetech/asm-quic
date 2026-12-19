import Proofs.QuicTPReadARM64CopyCID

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

def prepIndex : Identity → Nat
  | .original => 197
  | .initial => 227
  | .retry => 249

theorem prepDecode0 (k : Identity) :
    instruction ⟨prepIndex k + 0,by cases k <;> decide⟩ = .addSubImm .W64 .ADD (.gpr 0) .sp 96 false := by
  cases k <;> rfl

def prepOp0 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.sp+96),pc := s.pc+4}

theorem prepOpStep0 (k : Identity) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (prepareSite k + 0)) :
    Path engine os.profile a.b [observe a.b.entry (prepIndex k + 0) s] s (prepOp0 s) := by
  have pos : prepareSite k + 0 = 4 * (prepIndex k + 0) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨prepIndex k + 0,by cases k <;> decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [prepDecode0 k]
  evaluateScalar prepOp0
  rw [BitVec.add_comm]

theorem prepDecode1 (k : Identity) :
    instruction ⟨prepIndex k + 1,by cases k <;> decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 0 0 := by
  cases k <;> rfl

def prepOp1 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 0,pc := s.pc+4}

theorem prepOpStep1 (k : Identity) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (prepareSite k + 4)) :
    Path engine os.profile a.b [observe a.b.entry (prepIndex k + 1) s] s (prepOp1 s) := by
  have pos : prepareSite k + 4 = 4 * (prepIndex k + 1) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨prepIndex k + 1,by cases k <;> decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [prepDecode1 k]
  evaluateScalar prepOp1
  all_goals try rfl

theorem prepDecode2 (k : Identity) :
    instruction ⟨prepIndex k + 2,by cases k <;> decide⟩ = .cbz .W64 false (.gpr 25) 24 := by
  cases k <;> rfl

def prepOp2 (s : Arm64.State) : Arm64.State :=
  if reg s 25 = 0 then {s with pc := s.pc+24} else {s with pc := s.pc+4}

theorem prepOpStep2 (k : Identity) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (prepareSite k + 8)) :
    Path engine os.profile a.b [observe a.b.entry (prepIndex k + 2) s] s (prepOp2 s) := by
  have pos : prepareSite k + 8 = 4 * (prepIndex k + 2) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨prepIndex k + 2,by cases k <;> decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [prepDecode2 k]
  evaluateScalar prepOp2
  all_goals try rfl

end Quic.TPRead.ARM64
