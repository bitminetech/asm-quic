import Proofs.QuicOnClientHelloARM64SafeField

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

def inst668 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 21),pc := s.pc+4}

theorem at_inst668 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 668) :
    Path engine os.profile a.b [observe a.b.entry 167 s] s (inst668 s) := by
  apply wrapperAt e.geometry (size os _) ⟨167,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨167,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 21) .LSL 0 from rfl]
  evaluateScalar inst668
  all_goals try rfl

def inst672 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 22),pc := s.pc+4}

theorem at_inst672 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 672) :
    Path engine os.profile a.b [observe a.b.entry 168 s] s (inst672 s) := by
  apply wrapperAt e.geometry (size os _) ⟨168,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨168,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 22) .LSL 0 from rfl]
  evaluateScalar inst672
  all_goals try rfl

def inst752 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+32) (reg s 1),pc := s.pc+4}

theorem at_inst752 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 752)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+32) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 188 s] s (inst752 s) := by
  apply wrapperAt e.geometry (size os _) ⟨188,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨188,by decide⟩ = .str .X64 (.gpr 1) (.Offset .sp 32) from rfl]
  change s.mem.canWrite (s.sp + 32#64) 8 = true at access
  evaluateScalar inst752
  all_goals try rfl

def inst756 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 22),pc := s.pc+4}

theorem at_inst756 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 756) :
    Path engine os.profile a.b [observe a.b.entry 189 s] s (inst756 s) := by
  apply wrapperAt e.geometry (size os _) ⟨189,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨189,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 22) .LSL 0 from rfl]
  evaluateScalar inst756
  all_goals try rfl

end Quic.OnClientHello.ARM64
