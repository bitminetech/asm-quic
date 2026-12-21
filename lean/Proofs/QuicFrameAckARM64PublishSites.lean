import Proofs.QuicFrameAckARM64SaveFrame

namespace Quic.FrameAck.ARM64

open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execLogicalImm,execBitfield,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,Arm64.State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,extendVal,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,Arm64.State.readReg,Arm64.State.readReg64,Arm64.State.writeReg,
    Arm64.State.writeReg64,Arm64.State.setMem,Arm64.State.advancePC,Arm64.State.setPC,reg,Arm64.State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, *]))

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Arm64.State}

def inst552 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+176#64),pc := s.pc+4}

theorem at_inst552 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 552) :
    Path engine os.profile a.b [observe a.b.entry 138 s] s (inst552 s) := by
  apply wrapperAt e.geometry (size os _) ⟨138,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨138,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 176 false from rfl]
  evaluateScalar inst552
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def inst556 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 19-reg s 27),pc := s.pc+4}

theorem at_inst556 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 556) :
    Path engine os.profile a.b [observe a.b.entry 139 s] s (inst556 s) := by
  apply wrapperAt e.geometry (size os _) ⟨139,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨139,by decide⟩ = .addSubShift .W64 .SUB (.gpr 9) (.gpr 19) (.gpr 27) .LSL 0 from rfl]
  evaluateScalar inst556
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def inst560 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (reg s 1) (reg s 9)).write64 (reg s 1+0+8) (reg s 22),pc := s.pc+4}

theorem at_inst560 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 560)
    (lo : s.mem.canWrite (reg s 1) 8 = true) (hi : s.mem.canWrite (reg s 1+0+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 140 s] s (inst560 s) := by
  apply wrapperAt e.geometry (size os _) ⟨140,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨140,by decide⟩ = .stp .W64 (.gpr 9) (.gpr 22) (.Offset (.gpr 1) 0) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo hi
  evaluateScalar inst560
  all_goals try rfl

def inst564 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 28+88)),pc := s.pc+4}

theorem at_inst564 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 564)
    (lo : s.mem.canRead (reg s 28+88) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 141 s] s (inst564 s) := by
  apply wrapperAt e.geometry (size os _) ⟨141,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨141,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 28) 88) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo
  evaluateScalar inst564
  all_goals try rfl

def inst568 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (reg s 1+16) (reg s 26)).write64 (reg s 1+16+8) (reg s 10),pc := s.pc+4}

theorem at_inst568 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 568)
    (lo : s.mem.canWrite (reg s 1+16) 8 = true) (hi : s.mem.canWrite (reg s 1+16+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 142 s] s (inst568 s) := by
  apply wrapperAt e.geometry (size os _) ⟨142,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨142,by decide⟩ = .stp .W64 (.gpr 26) (.gpr 10) (.Offset (.gpr 1) 16) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo hi
  evaluateScalar inst568
  all_goals try rfl

def inst572 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 27),pc := s.pc+4}

theorem at_inst572 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 572) :
    Path engine os.profile a.b [observe a.b.entry 143 s] s (inst572 s) := by
  apply wrapperAt e.geometry (size os _) ⟨143,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨143,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 27) .LSL 0 from rfl]
  evaluateScalar inst572
  all_goals try rfl

def inst576 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 23),pc := s.pc+4}

theorem at_inst576 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 576) :
    Path engine os.profile a.b [observe a.b.entry 144 s] s (inst576 s) := by
  apply wrapperAt e.geometry (size os _) ⟨144,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨144,by decide⟩ = .logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 23) .LSL 0 from rfl]
  evaluateScalar inst576
  all_goals try rfl

end Quic.FrameAck.ARM64
