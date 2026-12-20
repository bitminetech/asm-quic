import Proofs.QuicOnClientHelloARM64CertifyProtocol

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

def inst1820 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 10),pc := s.pc+4}

theorem at_inst1820 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1820) :
    Path engine os.profile a.b [observe a.b.entry 455 s] s (inst1820 s) := by
  apply wrapperAt e.geometry (size os _) ⟨455,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨455,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst1820
  all_goals try rfl

def inst1824 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+0),pc := s.pc+4}

theorem at_inst1824 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1824) :
    Path engine os.profile a.b [observe a.b.entry 456 s] s (inst1824 s) := by
  apply wrapperAt e.geometry (size os _) ⟨456,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨456,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 0 false from rfl]
  evaluateScalar inst1824
  all_goals try rfl

def inst1828 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+8),pc := s.pc+4}

theorem at_inst1828 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1828) :
    Path engine os.profile a.b [observe a.b.entry 457 s] s (inst1828 s) := by
  apply wrapperAt e.geometry (size os _) ⟨457,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨457,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 8 false from rfl]
  evaluateScalar inst1828
  rw [BitVec.add_comm (8#64)]
  all_goals try rfl

def inst1832 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+18446744073709546968}

theorem at_inst1832 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1832) :
    Path engine os.profile a.b [observe a.b.entry 458 s] s (inst1832 s) := by
  apply wrapperAt e.geometry (size os _) ⟨458,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨458,by decide⟩ = .bl 18446744073709546968 from rfl]
  evaluateScalar inst1832
  all_goals try rfl

end Quic.OnClientHello.ARM64
