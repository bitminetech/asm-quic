import Proofs.QuicTPReadARM64Size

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

def sizeError0 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+20}

theorem sizeErrorStep0 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 300) (status : reg s 0 = 2) :
    Path engine os.profile a.b [observe a.b.entry 75 s] s (sizeError0 s) := by
  apply wrapperAt e.geometry (size os _) ⟨75,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨75,by decide⟩ = .cbz .W64 true (.gpr 0) 20 from rfl]
  change s.regs.read 0#5 = 2#64 at status
  evaluateScalar sizeError0
  all_goals try rfl

def sizeError1 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 0,pc := s.pc+4}

theorem sizeErrorStep1 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 320) :
    Path engine os.profile a.b [observe a.b.entry 80 s] s (sizeError1 s) := by
  apply wrapperAt e.geometry (size os _) ⟨80,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨80,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 0 0 from rfl]
  evaluateScalar sizeError1
  all_goals try rfl

def sizeError2 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 0,pc := s.pc+4}

theorem sizeErrorStep2 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 324) :
    Path engine os.profile a.b [observe a.b.entry 81 s] s (sizeError2 s) := by
  apply wrapperAt e.geometry (size os _) ⟨81,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨81,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 1) 0 0 from rfl]
  evaluateScalar sizeError2
  all_goals try rfl

def sizeError3 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+876}

theorem sizeErrorStep3 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 328) (status : reg s 0 = 0) :
    Path engine os.profile a.b [observe a.b.entry 82 s] s (sizeError3 s) := by
  apply wrapperAt e.geometry (size os _) ⟨82,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨82,by decide⟩ = .cbz .W64 false (.gpr 0) 876 from rfl]
  change s.regs.read 0#5 = 0#64 at status
  evaluateScalar sizeError3
  all_goals try rfl

end Quic.TPRead.ARM64
