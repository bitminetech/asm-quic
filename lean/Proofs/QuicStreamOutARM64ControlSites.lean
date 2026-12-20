import Proofs.QuicStreamOutARM64IndexFinish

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

def inst100 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 25 (s.mem.read64 (s.sp+8)),pc := s.pc+4}

theorem at_inst100 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 100)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 25 s] s (inst100 s) := by
  apply wrapperAt e.geometry (size os _) ⟨25,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨25,by decide⟩ = .ldr .W64 .X64 false (.gpr 25) (.Offset .sp 8) from rfl]
  change s.mem.canRead (s.sp+8#64) 8 = true at access
  evaluateScalar inst100
  all_goals try rfl

def inst104 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 8,pc := s.pc+4}

theorem at_inst104 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 104) :
    Path engine os.profile a.b [observe a.b.entry 26 s] s (inst104 s) := by
  apply wrapperAt e.geometry (size os _) ⟨26,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨26,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 8 0 from rfl]
  evaluateScalar inst104
  all_goals try rfl

def inst108 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+8) (reg s 9),pc := s.pc+4}

theorem at_inst108 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 108)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 27 s] s (inst108 s) := by
  apply wrapperAt e.geometry (size os _) ⟨27,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨27,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 8) from rfl]
  change s.mem.canWrite (s.sp+8#64) 8 = true at access
  evaluateScalar inst108
  all_goals try rfl

end Quic.StreamOut.ARM64
