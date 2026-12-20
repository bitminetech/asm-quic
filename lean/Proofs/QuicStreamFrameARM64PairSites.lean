import Proofs.QuicStreamFramePair
import Proofs.QuicStreamFrameARM64Fields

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

def inst384 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 ((s.mem.read8 (s.sp+48)).setWidth 64),pc := s.pc+4}

theorem at_inst384 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 384)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+48) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 96 s] s (inst384 s) := by
  apply wrapperAt e.geometry (size os _) ⟨96,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨96,by decide⟩ = .ldr .W32 .B8 false (.gpr 9) (.Offset .sp 48) from rfl]
  change s.mem.canRead (s.sp+48#64) 1 = true at access
  evaluateScalar inst384
  all_goals try rfl

def inst388 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write8 (reg s 21) ((reg s 9).setWidth 8),pc := s.pc+4}

theorem at_inst388 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 388)
    (access : s.mem.canWrite (reg s 21) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 97 s] s (inst388 s) := by
  apply wrapperAt e.geometry (size os _) ⟨97,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨97,by decide⟩ = .str .B8 (.gpr 9) (.Offset (.gpr 21) 0) from rfl]
  change s.mem.canWrite (s.regs.read 21#5) 1 = true at access
  evaluateScalar inst388
  all_goals try rfl

def inst392 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 ((s.mem.read8 (s.sp+49)).setWidth 64),pc := s.pc+4}

theorem at_inst392 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 392)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+49) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 98 s] s (inst392 s) := by
  apply wrapperAt e.geometry (size os _) ⟨98,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨98,by decide⟩ = .ldr .W32 .B8 false (.gpr 9) (.Offset .sp 49) from rfl]
  change s.mem.canRead (s.sp+49#64) 1 = true at access
  evaluateScalar inst392
  all_goals try rfl

def inst396 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write8 (reg s 21+1) ((reg s 9).setWidth 8),pc := s.pc+4}

theorem at_inst396 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 396)
    (access : s.mem.canWrite (reg s 21+1) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 99 s] s (inst396 s) := by
  apply wrapperAt e.geometry (size os _) ⟨99,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨99,by decide⟩ = .str .B8 (.gpr 9) (.Offset (.gpr 21) 1) from rfl]
  change s.mem.canWrite (s.regs.read 21#5+1#64) 1 = true at access
  evaluateScalar inst396
  all_goals try rfl

end Quic.StreamFrame.ARM64
