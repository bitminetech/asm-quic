import Proofs.QuicTPReadARM64Tag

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

def reject0 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+20}

theorem rejectStep0 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 184) (status : reg s 0 = 2) :
    Path engine os.profile a.b [observe a.b.entry 46 s] s (reject0 s) := by
  apply wrapperAt e.geometry (size os _) ⟨46,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨46,by decide⟩ = .cbz .W64 true (.gpr 0) 20 from rfl]
  change s.regs.read 0#5 = 2#64 at status
  evaluateScalar reject0
  all_goals try rfl

def reject1 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 0,pc := s.pc+4}

theorem rejectStep1 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 204) :
    Path engine os.profile a.b [observe a.b.entry 51 s] s (reject1 s) := by
  apply wrapperAt e.geometry (size os _) ⟨51,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨51,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 0 0 from rfl]
  evaluateScalar reject1
  all_goals try rfl

def reject2 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 0,pc := s.pc+4}

theorem rejectStep2 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 208) :
    Path engine os.profile a.b [observe a.b.entry 52 s] s (reject2 s) := by
  apply wrapperAt e.geometry (size os _) ⟨52,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨52,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 1) 0 0 from rfl]
  evaluateScalar reject2
  all_goals try rfl

def reject3 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+992}

theorem rejectStep3 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 212) (status : reg s 0 = 0) :
    Path engine os.profile a.b [observe a.b.entry 53 s] s (reject3 s) := by
  apply wrapperAt e.geometry (size os _) ⟨53,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨53,by decide⟩ = .cbz .W64 false (.gpr 0) 992 from rfl]
  change s.regs.read 0#5 = 0#64 at status
  evaluateScalar reject3
  all_goals try rfl

end Quic.TPRead.ARM64
