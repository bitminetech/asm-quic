import Proofs.QuicStreamOutARM64ThroughRecord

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

def inst368 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 23+40),pc := s.pc+4}

theorem at_inst368 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 368) :
    Path engine os.profile a.b [observe a.b.entry 92 s] s (inst368 s) := by
  apply wrapperAt e.geometry (size os _) ⟨92,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨92,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) (.gpr 23) 40 false from rfl]
  evaluateScalar inst368
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst584 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 23+40),pc := s.pc+4}

theorem at_inst584 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 584) :
    Path engine os.profile a.b [observe a.b.entry 146 s] s (inst584 s) := by
  apply wrapperAt e.geometry (size os _) ⟨146,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨146,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) (.gpr 23) 40 false from rfl]
  evaluateScalar inst584
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst796 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 23+40),pc := s.pc+4}

theorem at_inst796 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 796) :
    Path engine os.profile a.b [observe a.b.entry 199 s] s (inst796 s) := by
  apply wrapperAt e.geometry (size os _) ⟨199,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨199,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) (.gpr 23) 40 false from rfl]
  evaluateScalar inst796
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

end Quic.StreamOut.ARM64
