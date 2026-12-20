import Proofs.QuicAppFramesARM64IndexRun

namespace Quic.AppFrames.ARM64

open Arm64
open Quic.Baseline Quic.AppFrames.Registered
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

def inst776 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 24),pc := s.pc+4}

theorem at_inst776 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 776) :
    Path engine os.profile a.b [observe a.b.entry 194 s] s (inst776 s) := by
  apply wrapperAt e.geometry (size os _) ⟨194,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨194,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 24) .LSL 0 from rfl]
  evaluateScalar inst776
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst780 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+160) (reg s 0),pc := s.pc+4}

theorem at_inst780 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 780)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+160) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 195 s] s (inst780 s) := by
  apply wrapperAt e.geometry (size os _) ⟨195,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨195,by decide⟩ = .str .X64 (.gpr 0) (.Offset .sp 160) from rfl]
  change s.mem.canWrite (s.sp + 160#64) 8 = true at access
  evaluateScalar inst780
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst784 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 27+928),pc := s.pc+4}

theorem at_inst784 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 784) :
    Path engine os.profile a.b [observe a.b.entry 196 s] s (inst784 s) := by
  apply wrapperAt e.geometry (size os _) ⟨196,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨196,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) (.gpr 27) 928 false from rfl]
  evaluateScalar inst784
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst788 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+160),pc := s.pc+4}

theorem at_inst788 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 788) :
    Path engine os.profile a.b [observe a.b.entry 197 s] s (inst788 s) := by
  apply wrapperAt e.geometry (size os _) ⟨197,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨197,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 160 false from rfl]
  evaluateScalar inst788
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst792 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+168),pc := s.pc+4}

theorem at_inst792 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 792) :
    Path engine os.profile a.b [observe a.b.entry 198 s] s (inst792 s) := by
  apply wrapperAt e.geometry (size os _) ⟨198,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨198,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 168 false from rfl]
  evaluateScalar inst792
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

end Quic.AppFrames.ARM64
