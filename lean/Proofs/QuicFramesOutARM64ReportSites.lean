import Proofs.QuicFramesOutARM64Epilogue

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

def inst1160 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 21-reg s 24),pc := s.pc+4}

theorem at_inst1160 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1160) :
    Path engine os.profile a.b [observe a.b.entry 290 s] s (inst1160 s) := by
  apply wrapperAt e.geometry (size os _) ⟨290,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨290,by decide⟩ = .addSubShift .W64 .SUB (.gpr 9) (.gpr 21) (.gpr 24) .LSL 0 from rfl]
  evaluateScalar inst1160
  have diff (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
    rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64),BitVec.add_comm (~~~y) x,BitVec.add_assoc]
  rw [diff]
  all_goals try rfl

def inst1164 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 25) (reg s 9),pc := s.pc+4}

theorem at_inst1164 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1164)
    (access : s.mem.canWrite (reg s 25) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 291 s] s (inst1164 s) := by
  apply wrapperAt e.geometry (size os _) ⟨291,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨291,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 25) 0) from rfl]
  change s.mem.canWrite (s.regs.read 25) 8 = true at access
  simp at access
  evaluateScalar inst1164
  all_goals try rfl

def inst1168 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 0,pc := s.pc+4}

theorem at_inst1168 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1168) :
    Path engine os.profile a.b [observe a.b.entry 292 s] s (inst1168 s) := by
  apply wrapperAt e.geometry (size os _) ⟨292,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨292,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 0 0 from rfl]
  evaluateScalar inst1168
  all_goals try rfl

end Quic.FramesOut.ARM64
