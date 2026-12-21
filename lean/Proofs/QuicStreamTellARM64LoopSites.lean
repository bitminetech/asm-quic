import Proofs.QuicStreamTellARM64Byte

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

def inst508 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 1 (reg s 1+1)).write 9 ((s.mem.read8 (reg s 1)).setWidth 64),pc := s.pc+4}

theorem at_inst508 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 508)
    (access : s.mem.canRead (reg s 1) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 127 s] s (inst508 s) := by
  apply wrapperAt e.geometry (size os _) ⟨127,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨127,by decide⟩ = .ldr .W32 .B8 false (.gpr 9) (.PostIndex (.gpr 1) 1) from rfl]
  change s.mem.canRead (s.regs.read 1#5) 1 = true at access
  evaluateScalar inst508
  all_goals try rfl

def inst512 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 0+1),mem := s.mem.write8 (reg s 0) ((reg s 9).setWidth 8),pc := s.pc+4}

theorem at_inst512 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 512)
    (access : s.mem.canWrite (reg s 0) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 128 s] s (inst512 s) := by
  apply wrapperAt e.geometry (size os _) ⟨128,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨128,by decide⟩ = .str .B8 (.gpr 9) (.PostIndex (.gpr 0) 1) from rfl]
  change s.mem.canWrite (s.regs.read 0#5) 1 = true at access
  evaluateScalar inst512
  all_goals try rfl

def inst516 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (AddWithCarry64 (reg s 2) (~~~1#64) true).1, pstate := (AddWithCarry64 (reg s 2) (~~~1#64) true).2, pc := s.pc+4}

theorem at_inst516 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 516) :
    Path engine os.profile a.b [observe a.b.entry 129 s] s (inst516 s) := by
  apply wrapperAt e.geometry (size os _) ⟨129,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨129,by decide⟩ = .addSubImm .W64 .SUBS (.gpr 2) (.gpr 2) 1 false from rfl]
  evaluateScalar inst516
  all_goals try rfl

def inst520 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+(-12)} else {s with pc := s.pc+4}

theorem at_inst520 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 520) :
    Path engine os.profile a.b [observe a.b.entry 130 s] s (inst520 s) := by
  apply wrapperAt e.geometry (size os _) ⟨130,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨130,by decide⟩ = .bCond .NE (-12) from rfl]
  evaluateScalar inst520
  all_goals try rfl

end Quic.StreamTell.ARM64
