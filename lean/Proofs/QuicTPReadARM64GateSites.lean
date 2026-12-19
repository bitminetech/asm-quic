import Proofs.QuicTPReadARM64Handler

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

def gateOp0 (s : Arm64.State) : Arm64.State :=
  if reg s 25 = 0 then {s with pc := s.pc+4} else {s with pc := s.pc+324}

theorem gateOpStep0 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 880) :
    Path engine os.profile a.b [observe a.b.entry 220 s] s (gateOp0 s) := by
  apply wrapperAt e.geometry (size os _) ⟨220,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨220,by decide⟩ = .cbz .W64 true (.gpr 25) 324 from rfl]
  evaluateScalar gateOp0
  all_goals try rfl

def gateOp1 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+184}

theorem gateOpStep1 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 884) :
    Path engine os.profile a.b [observe a.b.entry 221 s] s (gateOp1 s) := by
  apply wrapperAt e.geometry (size os _) ⟨221,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨221,by decide⟩ = .b 184 from rfl]
  evaluateScalar gateOp1
  all_goals try rfl

def gateOp2 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+16)),pc := s.pc+4}

theorem gateOpStep2 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 888) (lo : s.mem.canRead (reg s 19+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 222 s] s (gateOp2 s) := by
  apply wrapperAt e.geometry (size os _) ⟨222,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨222,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 16) from rfl]
  change s.mem.canRead (s.regs.read 19#5+16#64) 8 = true at lo
  evaluateScalar gateOp2
  all_goals try rfl

def gateOp3 (s : Arm64.State) : Arm64.State :=
  if reg s 9 = 0 then {s with pc := s.pc+4} else {s with pc := s.pc+312}

theorem gateOpStep3 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 892) :
    Path engine os.profile a.b [observe a.b.entry 223 s] s (gateOp3 s) := by
  apply wrapperAt e.geometry (size os _) ⟨223,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨223,by decide⟩ = .cbz .W64 true (.gpr 9) 312 from rfl]
  evaluateScalar gateOp3
  all_goals try rfl

def gateOp4 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+172}

theorem gateOpStep4 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 896) :
    Path engine os.profile a.b [observe a.b.entry 224 s] s (gateOp4 s) := by
  apply wrapperAt e.geometry (size os _) ⟨224,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨224,by decide⟩ = .b 172 from rfl]
  evaluateScalar gateOp4
  all_goals try rfl

end Quic.TPRead.ARM64
