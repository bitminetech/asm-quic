import Proofs.QuicStreamTellARM64CopyBack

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

def inst384 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 25+24) (reg s 24),pc := s.pc+4}

theorem at_inst384 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 384)
    (access : s.mem.canWrite (reg s 25+24) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 96 s] s (inst384 s) := by
  apply wrapperAt e.geometry (size os _) ⟨96,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨96,by decide⟩ = .str .X64 (.gpr 24) (.Offset (.gpr 25) 24) from rfl]
  change s.mem.canWrite (s.regs.read 25#5+24#64) 8 = true at access
  evaluateScalar inst384
  all_goals try rfl

def inst388 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 25+32),pc := s.pc+4}

theorem at_inst388 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 388) :
    Path engine os.profile a.b [observe a.b.entry 97 s] s (inst388 s) := by
  apply wrapperAt e.geometry (size os _) ⟨97,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨97,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) (.gpr 25) 32 false from rfl]
  evaluateScalar inst388
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst392 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 22+24),pc := s.pc+4}

theorem at_inst392 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 392) :
    Path engine os.profile a.b [observe a.b.entry 98 s] s (inst392 s) := by
  apply wrapperAt e.geometry (size os _) ⟨98,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨98,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) (.gpr 22) 24 false from rfl]
  evaluateScalar inst392
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst396 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+96) (reg s 24),pc := s.pc+4}

theorem at_inst396 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 396)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+96) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 99 s] s (inst396 s) := by
  apply wrapperAt e.geometry (size os _) ⟨99,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨99,by decide⟩ = .str .X64 (.gpr 24) (.Offset .sp 96) from rfl]
  change s.mem.canWrite (s.sp+96#64) 8 = true at access
  evaluateScalar inst396
  all_goals try rfl

def inst400 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+96),pc := s.pc+4}

theorem at_inst400 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 400) :
    Path engine os.profile a.b [observe a.b.entry 100 s] s (inst400 s) := by
  apply wrapperAt e.geometry (size os _) ⟨100,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨100,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 96 false from rfl]
  evaluateScalar inst400
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

end Quic.StreamTell.ARM64
