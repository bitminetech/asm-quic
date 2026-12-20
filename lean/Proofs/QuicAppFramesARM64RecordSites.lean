import Proofs.QuicAppFramesARM64RecordLive

namespace Quic.AppFrames.ARM64

open Arm64
open Quic.Baseline Quic.AppFrames.Registered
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

def inst160 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 6,pc := s.pc+4}

theorem at_inst160 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 160) :
    Path engine os.profile a.b [observe a.b.entry 40 s] s (inst160 s) := by
  apply wrapperAt e.geometry (size os _) ⟨40,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨40,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 6 0 from rfl]
  evaluateScalar inst160
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst164 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp+32) (reg s 9)).write64 (s.sp+32+8) 0,pc := s.pc+4}

theorem at_inst164 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 164)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+32) 8 = true)
    (hi : s.mem.canWrite (s.sp+32+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 41 s] s (inst164 s) := by
  apply wrapperAt e.geometry (size os _) ⟨41,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨41,by decide⟩ = .stp .W64 (.gpr 9) .xzr (.Offset .sp 32) from rfl]
  simp at lo
  simp at hi
  evaluateScalar inst164
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst168 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 23),pc := s.pc+4}

theorem at_inst168 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 168) :
    Path engine os.profile a.b [observe a.b.entry 42 s] s (inst168 s) := by
  apply wrapperAt e.geometry (size os _) ⟨42,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨42,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 23) .LSL 0 from rfl]
  evaluateScalar inst168
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst172 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+32),pc := s.pc+4}

theorem at_inst172 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 172) :
    Path engine os.profile a.b [observe a.b.entry 43 s] s (inst172 s) := by
  apply wrapperAt e.geometry (size os _) ⟨43,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨43,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 32 false from rfl]
  evaluateScalar inst172
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst416 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 9,pc := s.pc+4}

theorem at_inst416 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 416) :
    Path engine os.profile a.b [observe a.b.entry 104 s] s (inst416 s) := by
  apply wrapperAt e.geometry (size os _) ⟨104,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨104,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 9 0 from rfl]
  evaluateScalar inst416
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst420 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp+32) (reg s 9)).write64 (s.sp+32+8) (reg s 24),pc := s.pc+4}

theorem at_inst420 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 420)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+32) 8 = true)
    (hi : s.mem.canWrite (s.sp+32+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 105 s] s (inst420 s) := by
  apply wrapperAt e.geometry (size os _) ⟨105,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨105,by decide⟩ = .stp .W64 (.gpr 9) (.gpr 24) (.Offset .sp 32) from rfl]
  simp at lo
  simp at hi
  evaluateScalar inst420
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst424 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 23),pc := s.pc+4}

theorem at_inst424 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 424) :
    Path engine os.profile a.b [observe a.b.entry 106 s] s (inst424 s) := by
  apply wrapperAt e.geometry (size os _) ⟨106,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨106,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 23) .LSL 0 from rfl]
  evaluateScalar inst424
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst428 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+32),pc := s.pc+4}

theorem at_inst428 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 428) :
    Path engine os.profile a.b [observe a.b.entry 107 s] s (inst428 s) := by
  apply wrapperAt e.geometry (size os _) ⟨107,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨107,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 32 false from rfl]
  evaluateScalar inst428
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst576 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 3,pc := s.pc+4}

theorem at_inst576 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 576) :
    Path engine os.profile a.b [observe a.b.entry 144 s] s (inst576 s) := by
  apply wrapperAt e.geometry (size os _) ⟨144,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨144,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 3 0 from rfl]
  evaluateScalar inst576
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst580 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp+32) (reg s 9)).write64 (s.sp+32+8) 0,pc := s.pc+4}

theorem at_inst580 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 580)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+32) 8 = true)
    (hi : s.mem.canWrite (s.sp+32+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 145 s] s (inst580 s) := by
  apply wrapperAt e.geometry (size os _) ⟨145,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨145,by decide⟩ = .stp .W64 (.gpr 9) .xzr (.Offset .sp 32) from rfl]
  simp at lo
  simp at hi
  evaluateScalar inst580
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst584 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 23),pc := s.pc+4}

theorem at_inst584 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 584) :
    Path engine os.profile a.b [observe a.b.entry 146 s] s (inst584 s) := by
  apply wrapperAt e.geometry (size os _) ⟨146,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨146,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 23) .LSL 0 from rfl]
  evaluateScalar inst584
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst588 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+32),pc := s.pc+4}

theorem at_inst588 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 588) :
    Path engine os.profile a.b [observe a.b.entry 147 s] s (inst588 s) := by
  apply wrapperAt e.geometry (size os _) ⟨147,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨147,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 32 false from rfl]
  evaluateScalar inst588
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst736 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 5,pc := s.pc+4}

theorem at_inst736 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 736) :
    Path engine os.profile a.b [observe a.b.entry 184 s] s (inst736 s) := by
  apply wrapperAt e.geometry (size os _) ⟨184,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨184,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 5 0 from rfl]
  evaluateScalar inst736
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst740 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp+32) (reg s 9)).write64 (s.sp+32+8) 0,pc := s.pc+4}

theorem at_inst740 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 740)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+32) 8 = true)
    (hi : s.mem.canWrite (s.sp+32+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 185 s] s (inst740 s) := by
  apply wrapperAt e.geometry (size os _) ⟨185,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨185,by decide⟩ = .stp .W64 (.gpr 9) .xzr (.Offset .sp 32) from rfl]
  simp at lo
  simp at hi
  evaluateScalar inst740
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst744 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 23),pc := s.pc+4}

theorem at_inst744 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 744) :
    Path engine os.profile a.b [observe a.b.entry 186 s] s (inst744 s) := by
  apply wrapperAt e.geometry (size os _) ⟨186,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨186,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 23) .LSL 0 from rfl]
  evaluateScalar inst744
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst748 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+32),pc := s.pc+4}

theorem at_inst748 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 748) :
    Path engine os.profile a.b [observe a.b.entry 187 s] s (inst748 s) := by
  apply wrapperAt e.geometry (size os _) ⟨187,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨187,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 32 false from rfl]
  evaluateScalar inst748
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

end Quic.AppFrames.ARM64
