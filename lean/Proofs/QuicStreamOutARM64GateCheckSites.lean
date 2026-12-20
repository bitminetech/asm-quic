import Proofs.QuicStreamOutARM64ThroughGate

namespace Quic.StreamOut.ARM64

open Arm64
open Quic.Baseline Quic.StreamOut.Registered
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

def inst168 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+56)),pc := s.pc+4}

theorem at_inst168 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 168)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+56) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 42 s] s (inst168 s) := by
  apply wrapperAt e.geometry (size os _) ⟨42,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨42,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 56) from rfl]
  change s.mem.canRead (s.sp+56#64) 8 = true at access
  evaluateScalar inst168
  all_goals try rfl

def inst172 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+204} else {s with pc := s.pc+4}

theorem at_inst172 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 172) :
    Path engine os.profile a.b [observe a.b.entry 43 s] s (inst172 s) := by
  apply wrapperAt e.geometry (size os _) ⟨43,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨43,by decide⟩ = .cbz .W64 false (.gpr 0) 204 from rfl]
  evaluateScalar inst172
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

def inst432 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+56)),pc := s.pc+4}

theorem at_inst432 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 432)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+56) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 108 s] s (inst432 s) := by
  apply wrapperAt e.geometry (size os _) ⟨108,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨108,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 56) from rfl]
  change s.mem.canRead (s.sp+56#64) 8 = true at access
  evaluateScalar inst432
  all_goals try rfl

def inst436 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+156} else {s with pc := s.pc+4}

theorem at_inst436 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 436) :
    Path engine os.profile a.b [observe a.b.entry 109 s] s (inst436 s) := by
  apply wrapperAt e.geometry (size os _) ⟨109,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨109,by decide⟩ = .cbz .W64 false (.gpr 0) 156 from rfl]
  evaluateScalar inst436
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

def inst656 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+56)),pc := s.pc+4}

theorem at_inst656 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 656)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+56) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 164 s] s (inst656 s) := by
  apply wrapperAt e.geometry (size os _) ⟨164,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨164,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 56) from rfl]
  change s.mem.canRead (s.sp+56#64) 8 = true at access
  evaluateScalar inst656
  all_goals try rfl

def inst660 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+156} else {s with pc := s.pc+4}

theorem at_inst660 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 660) :
    Path engine os.profile a.b [observe a.b.entry 165 s] s (inst660 s) := by
  apply wrapperAt e.geometry (size os _) ⟨165,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨165,by decide⟩ = .cbz .W64 false (.gpr 0) 156 from rfl]
  evaluateScalar inst660
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

end Quic.StreamOut.ARM64
