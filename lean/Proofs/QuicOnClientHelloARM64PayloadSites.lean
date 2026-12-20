import Proofs.QuicOnClientHelloARM64ReadHeader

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

private theorem difference (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
  rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64), BitVec.add_comm (~~~y) x, BitVec.add_assoc]

def inst836 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 22 - reg s 0),pc := s.pc+4}

theorem at_inst836 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 836) :
    Path engine os.profile a.b [observe a.b.entry 209 s] s (inst836 s) := by
  apply wrapperAt e.geometry (size os _) ⟨209,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨209,by decide⟩ = .addSubShift .W64 .SUB (.gpr 9) (.gpr 22) (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst836
  all_goals try rw [difference]
  all_goals try rfl

def inst840 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 1) (~~~reg s 9) true).2,pc := s.pc+4}

theorem at_inst840 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 840) :
    Path engine os.profile a.b [observe a.b.entry 210 s] s (inst840 s) := by
  apply wrapperAt e.geometry (size os _) ⟨210,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨210,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 1) (.gpr 9) .LSL 0 from rfl]
  evaluateScalar inst840
  all_goals try rfl

def inst844 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .HI s.pstate then {s with pc := s.pc+1128} else {s with pc := s.pc+4}

theorem at_inst844 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 844) :
    Path engine os.profile a.b [observe a.b.entry 211 s] s (inst844 s) := by
  apply wrapperAt e.geometry (size os _) ⟨211,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨211,by decide⟩ = .bCond .HI 1128 from rfl]
  evaluateScalar inst844
  all_goals try rfl

def inst848 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 0 + reg s 1),pc := s.pc+4}

theorem at_inst848 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 848) :
    Path engine os.profile a.b [observe a.b.entry 212 s] s (inst848 s) := by
  apply wrapperAt e.geometry (size os _) ⟨212,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨212,by decide⟩ = .addSubShift .W64 .ADD (.gpr 9) (.gpr 0) (.gpr 1) .LSL 0 from rfl]
  evaluateScalar inst848
  rw [BitVec.add_comm]
  all_goals try rfl

def inst852 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 9),pc := s.pc+4}

theorem at_inst852 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 852) :
    Path engine os.profile a.b [observe a.b.entry 213 s] s (inst852 s) := by
  apply wrapperAt e.geometry (size os _) ⟨213,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨213,by decide⟩ = .logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 9) .LSL 0 from rfl]
  evaluateScalar inst852
  all_goals try rfl

end Quic.OnClientHello.ARM64
