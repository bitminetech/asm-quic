import Proofs.QuicStreamTellARM64PublishCredit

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

def inst924 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 27+16),pc := s.pc+4}

theorem at_inst924 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 924) :
    Path engine os.profile a.b [observe a.b.entry 231 s] s (inst924 s) := by
  apply wrapperAt e.geometry (size os _) ⟨231,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨231,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) (.gpr 27) 16 false from rfl]
  evaluateScalar inst924
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst928 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 19),pc := s.pc+4}

theorem at_inst928 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 928) :
    Path engine os.profile a.b [observe a.b.entry 232 s] s (inst928 s) := by
  apply wrapperAt e.geometry (size os _) ⟨232,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨232,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 19) .LSL 0 from rfl]
  evaluateScalar inst928
  all_goals try rfl

def inst932 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 20),pc := s.pc+4}

theorem at_inst932 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 932) :
    Path engine os.profile a.b [observe a.b.entry 233 s] s (inst932 s) := by
  apply wrapperAt e.geometry (size os _) ⟨233,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨233,by decide⟩ = .logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 20) .LSL 0 from rfl]
  evaluateScalar inst932
  all_goals try rfl

end Quic.StreamTell.ARM64
