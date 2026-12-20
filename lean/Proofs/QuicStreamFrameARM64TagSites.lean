import Proofs.QuicStreamFrameARM64Byte

namespace Quic.StreamFrame.ARM64

open Arm64
open Quic.Baseline Quic.StreamFrame.Registered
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

def inst312 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 22+56)),pc := s.pc+4}

theorem at_inst312 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 312)
    (access : s.mem.canRead (reg s 22+56) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 78 s] s (inst312 s) := by
  apply wrapperAt e.geometry (size os _) ⟨78,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨78,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 22) 56) from rfl]
  change s.mem.canRead (s.regs.read 22#5+56#64) 8 = true at access
  evaluateScalar inst312
  all_goals try rfl

def inst316 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 21+reg s 10),pc := s.pc+4}

theorem at_inst316 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 316) :
    Path engine os.profile a.b [observe a.b.entry 79 s] s (inst316 s) := by
  apply wrapperAt e.geometry (size os _) ⟨79,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨79,by decide⟩ = .addSubShift .W64 .ADD (.gpr 21) (.gpr 21) (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst316
  all_goals rw [BitVec.add_comm]
  all_goals try rfl

def inst320 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (s.sp+56)),pc := s.pc+4}

theorem at_inst320 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 320)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+56) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 80 s] s (inst320 s) := by
  apply wrapperAt e.geometry (size os _) ⟨80,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨80,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset .sp 56) from rfl]
  change s.mem.canRead (s.sp+56#64) 8 = true at access
  evaluateScalar inst320
  all_goals try rfl

def inst324 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (14),pc := s.pc+4}

theorem at_inst324 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 324) :
    Path engine os.profile a.b [observe a.b.entry 81 s] s (inst324 s) := by
  apply wrapperAt e.geometry (size os _) ⟨81,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨81,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 14 0 from rfl]
  evaluateScalar inst324
  all_goals try rfl

def inst328 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9 ||| reg s 10),pc := s.pc+4}

theorem at_inst328 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 328) :
    Path engine os.profile a.b [observe a.b.entry 82 s] s (inst328 s) := by
  apply wrapperAt e.geometry (size os _) ⟨82,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨82,by decide⟩ = .logicalShift .W64 .ORR (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst328
  all_goals try rfl

def inst332 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 21+1),mem := s.mem.write8 (reg s 21) ((reg s 9).setWidth 8),pc := s.pc+4}

theorem at_inst332 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 332)
    (access : s.mem.canWrite (reg s 21) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 83 s] s (inst332 s) := by
  apply wrapperAt e.geometry (size os _) ⟨83,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨83,by decide⟩ = .str .B8 (.gpr 9) (.PostIndex (.gpr 21) 1) from rfl]
  change s.mem.canWrite (s.regs.read 21#5) 1 = true at access
  evaluateScalar inst332
  all_goals try rfl

end Quic.StreamFrame.ARM64
