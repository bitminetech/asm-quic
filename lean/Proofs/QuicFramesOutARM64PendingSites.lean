import Proofs.QuicFramesOutPendingOwner
import Proofs.QuicFramesOutPendingKey
import Proofs.QuicFramesOutARM64AckCost

namespace Quic.FramesOut.ARM64

open Arm64
open Quic.Baseline Quic.FramesOut.Registered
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

def inst140 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 19 - reg s 27),pc := s.pc+4}

theorem at_inst140 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 140) :
    Path engine os.profile a.b [observe a.b.entry 35 s] s (inst140 s) := by
  apply wrapperAt e.geometry (size os _) ⟨35,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨35,by decide⟩ = .addSubShift .W64 .SUB (.gpr 9) (.gpr 19) (.gpr 27) .LSL 0 from rfl]
  evaluateScalar inst140
  have diff (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
    rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64),BitVec.add_comm (~~~y) x,BitVec.add_assoc]
  rw [diff]
  all_goals try rfl

def inst144 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 s.sp (reg s 9)).write64 (s.sp+8) 0,pc := s.pc+4}

theorem at_inst144 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 144)
    (al : s.spAligned = true) (lo : s.mem.canWrite s.sp 8 = true)
    (hi : s.mem.canWrite (s.sp+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 36 s] s (inst144 s) := by
  apply wrapperAt e.geometry (size os _) ⟨36,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨36,by decide⟩ = .stp .W64 (.gpr 9) .xzr (.Offset .sp 0) from rfl]
  try simp at hi
  evaluateScalar inst144
  all_goals try rfl

def inst148 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 27),pc := s.pc+4}

theorem at_inst148 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 148) :
    Path engine os.profile a.b [observe a.b.entry 37 s] s (inst148 s) := by
  apply wrapperAt e.geometry (size os _) ⟨37,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨37,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 27) .LSL 0 from rfl]
  evaluateScalar inst148
  all_goals try rfl

def inst152 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp),pc := s.pc+4}

theorem at_inst152 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 152) :
    Path engine os.profile a.b [observe a.b.entry 38 s] s (inst152 s) := by
  apply wrapperAt e.geometry (size os _) ⟨38,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨38,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 0 false from rfl]
  evaluateScalar inst152
  all_goals try rfl

def inst156 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+8),pc := s.pc+4}

theorem at_inst156 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 156) :
    Path engine os.profile a.b [observe a.b.entry 39 s] s (inst156 s) := by
  apply wrapperAt e.geometry (size os _) ⟨39,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨39,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 8 false from rfl]
  evaluateScalar inst156
  all_goals rw [BitVec.add_comm]
  all_goals try rfl

def inst160 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 3 (s.sp+16),pc := s.pc+4}

theorem at_inst160 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 160) :
    Path engine os.profile a.b [observe a.b.entry 40 s] s (inst160 s) := by
  apply wrapperAt e.geometry (size os _) ⟨40,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨40,by decide⟩ = .addSubImm .W64 .ADD (.gpr 3) .sp 16 false from rfl]
  evaluateScalar inst160
  all_goals rw [BitVec.add_comm]
  all_goals try rfl

def inst168 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+16)),pc := s.pc+4}

theorem at_inst168 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 168)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 42 s] s (inst168 s) := by
  apply wrapperAt e.geometry (size os _) ⟨42,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨42,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 16) from rfl]
  change s.mem.canRead (s.sp + 16#64) 8 = true at access
  evaluateScalar inst168
  all_goals try rfl

def inst172 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+392} else {s with pc := s.pc+4}

theorem at_inst172 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 172) :
    Path engine os.profile a.b [observe a.b.entry 43 s] s (inst172 s) := by
  apply wrapperAt e.geometry (size os _) ⟨43,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨43,by decide⟩ = .cbz .W64 false (.gpr 0) 392 from rfl]
  evaluateScalar inst172
  all_goals try rfl

end Quic.FramesOut.ARM64
