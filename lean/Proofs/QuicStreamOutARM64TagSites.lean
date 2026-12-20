import Proofs.QuicStreamOutARM64Byte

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

def inst176 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 4,pc := s.pc+4}

theorem at_inst176 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 176) :
    Path engine os.profile a.b [observe a.b.entry 44 s] s (inst176 s) := by
  apply wrapperAt e.geometry (size os _) ⟨44,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨44,by decide⟩ = .moveWide .W32 .MOVZ (.gpr 9) 4 0 from rfl]
  evaluateScalar inst176
  all_goals try rfl

def inst180 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 21+1),mem := s.mem.write8 (reg s 21) ((reg s 9).setWidth 8),pc := s.pc+4}

theorem at_inst180 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 180)
    (access : s.mem.canWrite (reg s 21) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 45 s] s (inst180 s) := by
  apply wrapperAt e.geometry (size os _) ⟨45,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨45,by decide⟩ = .str .B8 (.gpr 9) (.PostIndex (.gpr 21) 1) from rfl]
  change s.mem.canWrite (s.regs.read 21#5) 1 = true at access
  evaluateScalar inst180
  all_goals try rfl

def inst440 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 5,pc := s.pc+4}

theorem at_inst440 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 440) :
    Path engine os.profile a.b [observe a.b.entry 110 s] s (inst440 s) := by
  apply wrapperAt e.geometry (size os _) ⟨110,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨110,by decide⟩ = .moveWide .W32 .MOVZ (.gpr 9) 5 0 from rfl]
  evaluateScalar inst440
  all_goals try rfl

def inst444 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 21+1),mem := s.mem.write8 (reg s 21) ((reg s 9).setWidth 8),pc := s.pc+4}

theorem at_inst444 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 444)
    (access : s.mem.canWrite (reg s 21) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 111 s] s (inst444 s) := by
  apply wrapperAt e.geometry (size os _) ⟨111,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨111,by decide⟩ = .str .B8 (.gpr 9) (.PostIndex (.gpr 21) 1) from rfl]
  change s.mem.canWrite (s.regs.read 21#5) 1 = true at access
  evaluateScalar inst444
  all_goals try rfl

def inst664 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 17,pc := s.pc+4}

theorem at_inst664 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 664) :
    Path engine os.profile a.b [observe a.b.entry 166 s] s (inst664 s) := by
  apply wrapperAt e.geometry (size os _) ⟨166,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨166,by decide⟩ = .moveWide .W32 .MOVZ (.gpr 9) 17 0 from rfl]
  evaluateScalar inst664
  all_goals try rfl

def inst668 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 21+1),mem := s.mem.write8 (reg s 21) ((reg s 9).setWidth 8),pc := s.pc+4}

theorem at_inst668 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 668)
    (access : s.mem.canWrite (reg s 21) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 167 s] s (inst668 s) := by
  apply wrapperAt e.geometry (size os _) ⟨167,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨167,by decide⟩ = .str .B8 (.gpr 9) (.PostIndex (.gpr 21) 1) from rfl]
  change s.mem.canWrite (s.regs.read 21#5) 1 = true at access
  evaluateScalar inst668
  all_goals try rfl

end Quic.StreamOut.ARM64
