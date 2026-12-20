import Proofs.QuicAppFramesARM64Epilogue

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

def inst892 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 21-reg s 25),pc := s.pc+4}

theorem at_inst892 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 892) :
    Path engine os.profile a.b [observe a.b.entry 223 s] s (inst892 s) := by
  apply wrapperAt e.geometry (size os _) ⟨223,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨223,by decide⟩ = .addSubShift .W64 .SUB (.gpr 9) (.gpr 21) (.gpr 25) .LSL 0 from rfl]
  evaluateScalar inst892
  have diff (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
    rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64),BitVec.add_comm (~~~y) x,BitVec.add_assoc]
  rw [diff]
  all_goals try rfl

def inst896 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 28) (reg s 9),pc := s.pc+4}

theorem at_inst896 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 896)
    (access : s.mem.canWrite (reg s 28) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 224 s] s (inst896 s) := by
  apply wrapperAt e.geometry (size os _) ⟨224,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨224,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 28) 0) from rfl]
  change s.mem.canWrite (s.regs.read 28) 8 = true at access
  simp at access
  evaluateScalar inst896
  all_goals try rfl

def inst900 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 0,pc := s.pc+4}

theorem at_inst900 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 900) :
    Path engine os.profile a.b [observe a.b.entry 225 s] s (inst900 s) := by
  apply wrapperAt e.geometry (size os _) ⟨225,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨225,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 0 0 from rfl]
  evaluateScalar inst900
  all_goals try rfl

end Quic.AppFrames.ARM64
