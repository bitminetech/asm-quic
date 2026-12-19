import Proofs.QuicTPReadARM64CIDExecute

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

def clearOp0 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+208}

theorem clearOpStep0 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 844) :
    Path engine os.profile a.b [observe a.b.entry 211 s] s (clearOp0 s) := by
  apply wrapperAt e.geometry (size os _) ⟨211,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨211,by decide⟩ = .b 208 from rfl]
  evaluateScalar clearOp0
  all_goals try rfl

def clearOp1 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+88}

theorem clearOpStep1 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 964) :
    Path engine os.profile a.b [observe a.b.entry 241 s] s (clearOp1 s) := by
  apply wrapperAt e.geometry (size os _) ⟨241,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨241,by decide⟩ = .b 88 from rfl]
  evaluateScalar clearOp1
  all_goals try rfl

def clearOp2 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp+96) 0).write64 (s.sp+96+8) 0,pc := s.pc+4}

theorem clearOpStep2 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1052)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+96) 8 = true)
    (hi : s.mem.canWrite (s.sp+96+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 263 s] s (clearOp2 s) := by
  apply wrapperAt e.geometry (size os _) ⟨263,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨263,by decide⟩ = .stp .W64 .xzr .xzr (.Offset .sp 96) from rfl]
  simp at lo
  simp at hi
  evaluateScalar clearOp2
  all_goals try rfl

def clearOp3 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp+112) 0).write64 (s.sp+112+8) 0,pc := s.pc+4}

theorem clearOpStep3 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1056)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+112) 8 = true)
    (hi : s.mem.canWrite (s.sp+112+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 264 s] s (clearOp3 s) := by
  apply wrapperAt e.geometry (size os _) ⟨264,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨264,by decide⟩ = .stp .W64 .xzr .xzr (.Offset .sp 112) from rfl]
  simp at lo
  simp at hi
  evaluateScalar clearOp3
  all_goals try rfl

def clearOp4 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+152)),pc := s.pc+4}

theorem clearOpStep4 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1060) (al : s.spAligned = true) (lo : s.mem.canRead (s.sp+152) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 265 s] s (clearOp4 s) := by
  apply wrapperAt e.geometry (size os _) ⟨265,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨265,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 152) from rfl]
  simp at lo
  evaluateScalar clearOp4
  all_goals try rfl

def clearOp5 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+140} else {s with pc := s.pc+4}

theorem clearOpStep5 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1064) :
    Path engine os.profile a.b [observe a.b.entry 266 s] s (clearOp5 s) := by
  apply wrapperAt e.geometry (size os _) ⟨266,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨266,by decide⟩ = .cbz .W64 false (.gpr 0) 140 from rfl]
  evaluateScalar clearOp5
  all_goals try rfl

end Quic.TPRead.ARM64
