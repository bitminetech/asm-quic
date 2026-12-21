import Proofs.QuicFramesOutARM64CryptoChoose

namespace Quic.FramesOut.ARM64

open Arm64
open Quic.Baseline Quic.FramesOut.Registered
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

def inst652 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 13 6,pc := s.pc+4}

theorem at_inst652 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 652) :
    Path engine os.profile a.b [observe a.b.entry 163 s] s (inst652 s) := by
  apply wrapperAt e.geometry (size os _) ⟨163,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨163,by decide⟩ = .moveWide .W32 .MOVZ (.gpr 13) 6 0 from rfl]
  evaluateScalar inst652
  all_goals try rfl

def inst656 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 21+1),mem := s.mem.write8 (reg s 21) ((reg s 13).setWidth 8),pc := s.pc+4}

theorem at_inst656 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 656)
    (access : s.mem.canWrite (reg s 21) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 164 s] s (inst656 s) := by
  apply wrapperAt e.geometry (size os _) ⟨164,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨164,by decide⟩ = .str .B8 (.gpr 13) (.PostIndex (.gpr 21) 1) from rfl]
  change s.mem.canWrite (s.regs.read 21#5) 1 = true at access
  evaluateScalar inst656
  all_goals try rfl

def inst1120 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 1,pc := s.pc+4}

theorem at_inst1120 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1120) :
    Path engine os.profile a.b [observe a.b.entry 280 s] s (inst1120 s) := by
  apply wrapperAt e.geometry (size os _) ⟨280,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨280,by decide⟩ = .moveWide .W32 .MOVZ (.gpr 9) 1 0 from rfl]
  evaluateScalar inst1120
  all_goals try rfl

def inst1124 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 21+1),mem := s.mem.write8 (reg s 21) ((reg s 9).setWidth 8),pc := s.pc+4}

theorem at_inst1124 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1124)
    (access : s.mem.canWrite (reg s 21) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 281 s] s (inst1124 s) := by
  apply wrapperAt e.geometry (size os _) ⟨281,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨281,by decide⟩ = .str .B8 (.gpr 9) (.PostIndex (.gpr 21) 1) from rfl]
  change s.mem.canWrite (s.regs.read 21#5) 1 = true at access
  evaluateScalar inst1124
  all_goals try rfl

def inst660 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp+80) (reg s 9)).write64 (s.sp+88) (reg s 12),pc := s.pc+4}

theorem at_inst660 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 660)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+80) 8 = true)
    (hi : s.mem.canWrite (s.sp+88) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 165 s] s (inst660 s) := by
  apply wrapperAt e.geometry (size os _) ⟨165,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨165,by decide⟩ = .stp .W64 (.gpr 9) (.gpr 12) (.Offset .sp 80) from rfl]
  have eq : s.sp+80+8 = s.sp+88 := by rw [BitVec.add_assoc];rfl
  change s.mem.canWrite (s.sp+80#64) 8 = true at lo
  change s.mem.canWrite (s.sp+88#64) 8 = true at hi
  change s.sp+80#64+8#64 = s.sp+88#64 at eq
  evaluateScalar inst660
  all_goals try rw [eq]
  all_goals try rfl

def inst664 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 21),pc := s.pc+4}

theorem at_inst664 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 664) :
    Path engine os.profile a.b [observe a.b.entry 166 s] s (inst664 s) := by
  apply wrapperAt e.geometry (size os _) ⟨166,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨166,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 21) .LSL 0 from rfl]
  evaluateScalar inst664
  all_goals try rfl

def inst668 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 9),pc := s.pc+4}

theorem at_inst668 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 668) :
    Path engine os.profile a.b [observe a.b.entry 167 s] s (inst668 s) := by
  apply wrapperAt e.geometry (size os _) ⟨167,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨167,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 9) .LSL 0 from rfl]
  evaluateScalar inst668
  all_goals try rfl

end Quic.FramesOut.ARM64
