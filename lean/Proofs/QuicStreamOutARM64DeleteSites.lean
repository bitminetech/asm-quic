import Proofs.QuicStreamOutRemovePost
import Proofs.QuicStreamOutARM64AdvanceLoss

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

def inst888 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 20+128),pc := s.pc+4}

theorem at_inst888 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 888) :
    Path engine os.profile a.b [observe a.b.entry 222 s] s (inst888 s) := by
  apply wrapperAt e.geometry (size os _) ⟨222,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨222,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) (.gpr 20) 128 false from rfl]
  evaluateScalar inst888
  rw [BitVec.add_comm]

def inst892 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 4,pc := s.pc+4}

theorem at_inst892 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 892) :
    Path engine os.profile a.b [observe a.b.entry 223 s] s (inst892 s) := by
  apply wrapperAt e.geometry (size os _) ⟨223,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨223,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 1) 4 0 from rfl]
  evaluateScalar inst892
  all_goals try rfl

def inst896 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 s.sp 0).write64 (s.sp+8) (reg s 1),pc := s.pc+4}

theorem at_inst896 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 896)
    (al : s.spAligned = true) (lo : s.mem.canWrite s.sp 8 = true)
    (hi : s.mem.canWrite (s.sp+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 224 s] s (inst896 s) := by
  apply wrapperAt e.geometry (size os _) ⟨224,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨224,by decide⟩ = .stp .W64 .xzr (.gpr 1) (.Offset .sp 0) from rfl]
  simp at hi
  evaluateScalar inst896
  all_goals try rfl

def inst900 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 s.sp,pc := s.pc+4}

theorem at_inst900 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 900) :
    Path engine os.profile a.b [observe a.b.entry 225 s] s (inst900 s) := by
  apply wrapperAt e.geometry (size os _) ⟨225,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨225,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 0 false from rfl]
  evaluateScalar inst900
  all_goals try rfl

def inst908 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+(-80)}

theorem at_inst908 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 908) :
    Path engine os.profile a.b [observe a.b.entry 227 s] s (inst908 s) := by
  apply wrapperAt e.geometry (size os _) ⟨227,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨227,by decide⟩ = .b (-80) from rfl]
  evaluateScalar inst908
  all_goals try rfl

end Quic.StreamOut.ARM64
