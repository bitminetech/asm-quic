import Proofs.QuicStreamTellARM64ReleaseRun

namespace Quic.StreamTell.ARM64

open Arm64
open Quic.Baseline Quic.StreamTell.Registered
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

def inst1036 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 20-reg s 27),pc := s.pc+4}

theorem at_inst1036 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1036) :
    Path engine os.profile a.b [observe a.b.entry 259 s] s (inst1036 s) := by
  apply wrapperAt e.geometry (size os _) ⟨259,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨259,by decide⟩ = .addSubShift .W64 .SUB (.gpr 9) (.gpr 20) (.gpr 27) .LSL 0 from rfl]
  evaluateScalar inst1036
  rw [BitVec.neg_eq_not_add]
  ac_rfl
  all_goals try rfl

def inst1040 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+96) (reg s 9),pc := s.pc+4}

theorem at_inst1040 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1040)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+96) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 260 s] s (inst1040 s) := by
  apply wrapperAt e.geometry (size os _) ⟨260,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨260,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 96) from rfl]
  change s.mem.canWrite (s.sp+96#64) 8 = true at access
  evaluateScalar inst1040
  all_goals try rfl

def inst1044 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+96),pc := s.pc+4}

theorem at_inst1044 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1044) :
    Path engine os.profile a.b [observe a.b.entry 261 s] s (inst1044 s) := by
  apply wrapperAt e.geometry (size os _) ⟨261,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨261,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 96 false from rfl]
  evaluateScalar inst1044
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst1048 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 27),pc := s.pc+4}

theorem at_inst1048 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1048) :
    Path engine os.profile a.b [observe a.b.entry 262 s] s (inst1048 s) := by
  apply wrapperAt e.geometry (size os _) ⟨262,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨262,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 27) .LSL 0 from rfl]
  evaluateScalar inst1048
  all_goals try rfl

def inst1056 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 1,pc := s.pc+4}

theorem at_inst1056 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1056) :
    Path engine os.profile a.b [observe a.b.entry 264 s] s (inst1056 s) := by
  apply wrapperAt e.geometry (size os _) ⟨264,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨264,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 1 0 from rfl]
  evaluateScalar inst1056
  all_goals try rfl

def inst1060 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+8}

theorem at_inst1060 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1060) :
    Path engine os.profile a.b [observe a.b.entry 265 s] s (inst1060 s) := by
  apply wrapperAt e.geometry (size os _) ⟨265,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨265,by decide⟩ = .b 8 from rfl]
  evaluateScalar inst1060
  all_goals try rfl

end Quic.StreamTell.ARM64
