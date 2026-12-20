import Proofs.QuicOnClientHelloARM64KeyHeader

namespace Quic.OnClientHello.ARM64

open Arm64
open Quic.Baseline Quic.OnClientHello.Registered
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

def inst1568 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (reg s 0 + reg s 1),pc := s.pc+4}

theorem at_inst1568 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1568) :
    Path engine os.profile a.b [observe a.b.entry 392 s] s (inst1568 s) := by
  apply wrapperAt e.geometry (size os _) ⟨392,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨392,by decide⟩ = .addSubShift .W64 .ADD (.gpr 10) (.gpr 0) (.gpr 1) .LSL 0 from rfl]
  evaluateScalar inst1568
  rw [BitVec.add_comm]

def inst1572 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~reg s 25) true).2,pc := s.pc+4}

theorem at_inst1572 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1572) :
    Path engine os.profile a.b [observe a.b.entry 393 s] s (inst1572 s) := by
  apply wrapperAt e.geometry (size os _) ⟨393,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨393,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 25) .LSL 0 from rfl]
  evaluateScalar inst1572
  all_goals try rfl

def inst1576 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+396} else {s with pc := s.pc+4}

theorem at_inst1576 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1576) :
    Path engine os.profile a.b [observe a.b.entry 394 s] s (inst1576 s) := by
  apply wrapperAt e.geometry (size os _) ⟨394,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨394,by decide⟩ = .bCond .HI 396 from rfl]
  evaluateScalar inst1576
  all_goals try rfl

end Quic.OnClientHello.ARM64
