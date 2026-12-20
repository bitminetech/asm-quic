import Proofs.QuicOnClientHelloARM64MatchFlag

namespace Quic.OnClientHello.ARM64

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

def inst1744 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+8)),pc := s.pc+4}

theorem at_inst1744 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1744)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 436 s] s (inst1744 s) := by
  apply wrapperAt e.geometry (size os _) ⟨436,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨436,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 8) from rfl]
  simp at access
  evaluateScalar inst1744
  all_goals try rfl

def inst1748 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+(-1088)} else {s with pc := s.pc+4}

theorem at_inst1748 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1748) :
    Path engine os.profile a.b [observe a.b.entry 437 s] s (inst1748 s) := by
  apply wrapperAt e.geometry (size os _) ⟨437,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨437,by decide⟩ = .cbz .W64 false (.gpr 0) (-1088) from rfl]
  evaluateScalar inst1748
  all_goals try rfl

def inst1836 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+8)),pc := s.pc+4}

theorem at_inst1836 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1836)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 459 s] s (inst1836 s) := by
  apply wrapperAt e.geometry (size os _) ⟨459,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨459,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 8) from rfl]
  simp at access
  evaluateScalar inst1836
  all_goals try rfl

def inst1840 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+(-1180)} else {s with pc := s.pc+4}

theorem at_inst1840 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1840) :
    Path engine os.profile a.b [observe a.b.entry 460 s] s (inst1840 s) := by
  apply wrapperAt e.geometry (size os _) ⟨460,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨460,by decide⟩ = .cbz .W64 false (.gpr 0) (-1180) from rfl]
  evaluateScalar inst1840
  all_goals try rfl

end Quic.OnClientHello.ARM64
