import Proofs.QuicStreamOutARM64Attempt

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

def inst1216 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (s.sp+80)),pc := s.pc+4}

theorem at_inst1216 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1216)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+80) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 304 s] s (inst1216 s) := by
  apply wrapperAt e.geometry (size os _) ⟨304,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨304,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset .sp 80) from rfl]
  simp at access
  evaluateScalar inst1216
  all_goals try rfl

def inst1220 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 21-reg s 9),pc := s.pc+4}

theorem at_inst1220 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1220) :
    Path engine os.profile a.b [observe a.b.entry 305 s] s (inst1220 s) := by
  apply wrapperAt e.geometry (size os _) ⟨305,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨305,by decide⟩ = .addSubShift .W64 .SUB (.gpr 9) (.gpr 21) (.gpr 9) .LSL 0 from rfl]
  evaluateScalar inst1220
  have diff (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
    rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64),BitVec.add_comm (~~~y) x,BitVec.add_assoc]
  rw [diff]
  all_goals try rfl

def inst1224 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 28) (reg s 9),pc := s.pc+4}

theorem at_inst1224 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1224)
    (access : s.mem.canWrite (reg s 28) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 306 s] s (inst1224 s) := by
  apply wrapperAt e.geometry (size os _) ⟨306,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨306,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 28) 0) from rfl]
  change s.mem.canWrite (s.regs.read 28) 8 = true at access
  simp at access
  evaluateScalar inst1224
  all_goals try rfl

def inst1228 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 0,pc := s.pc+4}

theorem at_inst1228 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1228) :
    Path engine os.profile a.b [observe a.b.entry 307 s] s (inst1228 s) := by
  apply wrapperAt e.geometry (size os _) ⟨307,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨307,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 0 0 from rfl]
  evaluateScalar inst1228
  all_goals try rfl

end Quic.StreamOut.ARM64
