import Proofs.QuicStreamFrameARM64ThroughReader

namespace Quic.StreamFrame.ARM64

open Arm64
open Quic.Baseline Quic.StreamFrame.Registered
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

def inst308 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+4} else {s with pc := s.pc+180}

theorem at_inst308 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 308) :
    Path engine os.profile a.b [observe a.b.entry 77 s] s (inst308 s) := by
  apply wrapperAt e.geometry (size os _) ⟨77,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨77,by decide⟩ = .cbz .W64 true (.gpr 0) 180 from rfl]
  evaluateScalar inst308
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

end Quic.StreamFrame.ARM64
