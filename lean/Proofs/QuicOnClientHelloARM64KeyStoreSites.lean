import Proofs.QuicOnClientHelloARM64InnerOffers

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

def inst1480 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 1),pc := s.pc+4}

theorem at_inst1480 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1480) :
    Path engine os.profile a.b [observe a.b.entry 370 s] s (inst1480 s) := by
  apply wrapperAt e.geometry (size os _) ⟨370,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨370,by decide⟩ = .logicalShift .W64 .ORR (.gpr 9) .xzr (.gpr 1) .LSL 0 from rfl]
  evaluateScalar inst1480
  all_goals try rfl

def inst1484 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 25),pc := s.pc+4}

theorem at_inst1484 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1484) :
    Path engine os.profile a.b [observe a.b.entry 371 s] s (inst1484 s) := by
  apply wrapperAt e.geometry (size os _) ⟨371,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨371,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 25) .LSL 0 from rfl]
  evaluateScalar inst1484
  all_goals try rfl

def inst1488 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+32) (reg s 9),pc := s.pc+4}

theorem at_inst1488 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1488)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+32) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 372 s] s (inst1488 s) := by
  apply wrapperAt e.geometry (size os _) ⟨372,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨372,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 32) from rfl]
  change s.mem.canWrite (s.sp + 32#64) 8 = true at access
  evaluateScalar inst1488
  all_goals try rfl

end Quic.OnClientHello.ARM64
