import Proofs.QuicStreamFrameARM64PutReturn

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

def inst132 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 8,pc := s.pc+4}

theorem at_inst132 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 132) :
    Path engine os.profile a.b [observe a.b.entry 33 s] s (inst132 s) := by
  apply wrapperAt e.geometry (size os _) ⟨33,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨33,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 8 0 from rfl]
  evaluateScalar inst132
  all_goals try rfl

def inst136 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 s.sp (reg s 9),pc := s.pc+4}

theorem at_inst136 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 136)
    (al : s.spAligned = true) (access : s.mem.canWrite s.sp 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 34 s] s (inst136 s) := by
  apply wrapperAt e.geometry (size os _) ⟨34,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨34,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 0) from rfl]
  evaluateScalar inst136
  all_goals try rfl

def inst140 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 20+32),pc := s.pc+4}

theorem at_inst140 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 140) :
    Path engine os.profile a.b [observe a.b.entry 35 s] s (inst140 s) := by
  apply wrapperAt e.geometry (size os _) ⟨35,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨35,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) (.gpr 20) 32 false from rfl]
  evaluateScalar inst140
  rw [BitVec.add_comm]
  all_goals try rfl

def inst144 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 s.sp,pc := s.pc+4}

theorem at_inst144 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 144) :
    Path engine os.profile a.b [observe a.b.entry 36 s] s (inst144 s) := by
  apply wrapperAt e.geometry (size os _) ⟨36,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨36,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 0 false from rfl]
  evaluateScalar inst144
  all_goals try rfl

def inst148 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+8),pc := s.pc+4}

theorem at_inst148 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 148) :
    Path engine os.profile a.b [observe a.b.entry 37 s] s (inst148 s) := by
  apply wrapperAt e.geometry (size os _) ⟨37,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨37,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 8 false from rfl]
  evaluateScalar inst148
  rw [BitVec.add_comm]
  all_goals try rfl

def inst156 (s : Arm64.State) : Arm64.State :=
  if reg s 0 ≠ 0 then {s with pc := s.pc+332} else {s with pc := s.pc+4}

theorem at_inst156 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 156) :
    Path engine os.profile a.b [observe a.b.entry 39 s] s (inst156 s) := by
  apply wrapperAt e.geometry (size os _) ⟨39,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨39,by decide⟩ = .cbz .W64 true (.gpr 0) 332 from rfl]
  evaluateScalar inst156
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

def inst160 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 22),pc := s.pc+4}

theorem at_inst160 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 160) :
    Path engine os.profile a.b [observe a.b.entry 40 s] s (inst160 s) := by
  apply wrapperAt e.geometry (size os _) ⟨40,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨40,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0 from rfl]
  evaluateScalar inst160
  all_goals try rfl

def inst164 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 s.sp,pc := s.pc+4}

theorem at_inst164 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 164) :
    Path engine os.profile a.b [observe a.b.entry 41 s] s (inst164 s) := by
  apply wrapperAt e.geometry (size os _) ⟨41,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨41,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 0 false from rfl]
  evaluateScalar inst164
  all_goals try rfl

def inst168 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+24),pc := s.pc+4}

theorem at_inst168 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 168) :
    Path engine os.profile a.b [observe a.b.entry 42 s] s (inst168 s) := by
  apply wrapperAt e.geometry (size os _) ⟨42,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨42,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 24 false from rfl]
  evaluateScalar inst168
  rw [BitVec.add_comm]
  all_goals try rfl

def inst176 (s : Arm64.State) : Arm64.State :=
  if reg s 0 ≠ 0 then {s with pc := s.pc+312} else {s with pc := s.pc+4}

theorem at_inst176 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 176) :
    Path engine os.profile a.b [observe a.b.entry 44 s] s (inst176 s) := by
  apply wrapperAt e.geometry (size os _) ⟨44,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨44,by decide⟩ = .cbz .W64 true (.gpr 0) 312 from rfl]
  evaluateScalar inst176
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

end Quic.StreamFrame.ARM64
