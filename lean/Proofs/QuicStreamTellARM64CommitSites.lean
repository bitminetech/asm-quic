import Proofs.QuicStreamTellARM64Epilogue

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

def inst1068 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 26) (reg s 0),pc := s.pc+4}

theorem at_inst1068 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1068)
    (access : s.mem.canWrite (reg s 26) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 267 s] s (inst1068 s) := by
  apply wrapperAt e.geometry (size os _) ⟨267,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨267,by decide⟩ = .str .X64 (.gpr 0) (.Offset (.gpr 26) 0) from rfl]
  change s.mem.canWrite (s.regs.read 26#5) 8 = true at access
  evaluateScalar inst1068
  all_goals try rfl

def inst1072 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 0,pc := s.pc+4}

theorem at_inst1072 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1072) :
    Path engine os.profile a.b [observe a.b.entry 268 s] s (inst1072 s) := by
  apply wrapperAt e.geometry (size os _) ⟨268,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨268,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 0 0 from rfl]
  evaluateScalar inst1072
  all_goals try rfl

end Quic.StreamTell.ARM64
