import Proofs.QuicFramesOutARM64AfterPut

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

def inst340 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 21),pc := s.pc+4}

theorem at_inst340 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 340) :
    Path engine os.profile a.b [observe a.b.entry 85 s] s (inst340 s) := by
  apply wrapperAt e.geometry (size os _) ⟨85,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨85,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 21) .LSL 0 from rfl]
  evaluateScalar inst340
  all_goals try rfl

def inst344 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.mem.read64 (reg s 19+80)),pc := s.pc+4}

theorem at_inst344 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 344)
    (access : s.mem.canRead (reg s 19+80) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 86 s] s (inst344 s) := by
  apply wrapperAt e.geometry (size os _) ⟨86,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨86,by decide⟩ = .ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 19) 80) from rfl]
  change s.mem.canRead (s.regs.read 19#5+80#64) 8 = true at access
  evaluateScalar inst344
  all_goals try rfl

def inst348 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+32) (reg s 1),pc := s.pc+4}

theorem at_inst348 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 348)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+32) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 87 s] s (inst348 s) := by
  apply wrapperAt e.geometry (size os _) ⟨87,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨87,by decide⟩ = .str .X64 (.gpr 1) (.Offset .sp 32) from rfl]
  change s.mem.canWrite (s.sp + 32#64) 8 = true at access
  evaluateScalar inst348
  all_goals try rfl

def inst352 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 8,pc := s.pc+4}

theorem at_inst352 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 352) :
    Path engine os.profile a.b [observe a.b.entry 88 s] s (inst352 s) := by
  apply wrapperAt e.geometry (size os _) ⟨88,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨88,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 2) 8 0 from rfl]
  evaluateScalar inst352
  all_goals try rfl

def inst356 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+40) (reg s 2),pc := s.pc+4}

theorem at_inst356 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 356)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+40) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 89 s] s (inst356 s) := by
  apply wrapperAt e.geometry (size os _) ⟨89,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨89,by decide⟩ = .str .X64 (.gpr 2) (.Offset .sp 40) from rfl]
  change s.mem.canWrite (s.sp + 40#64) 8 = true at access
  evaluateScalar inst356
  all_goals try rfl

def inst360 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+64) (reg s 0),pc := s.pc+4}

theorem at_inst360 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 360)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+64) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 90 s] s (inst360 s) := by
  apply wrapperAt e.geometry (size os _) ⟨90,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨90,by decide⟩ = .str .X64 (.gpr 0) (.Offset .sp 64) from rfl]
  change s.mem.canWrite (s.sp + 64#64) 8 = true at access
  evaluateScalar inst360
  all_goals try rfl

def inst364 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.sp+32),pc := s.pc+4}

theorem at_inst364 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 364) :
    Path engine os.profile a.b [observe a.b.entry 91 s] s (inst364 s) := by
  apply wrapperAt e.geometry (size os _) ⟨91,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨91,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) .sp 32 false from rfl]
  evaluateScalar inst364
  all_goals rw [BitVec.add_comm]
  all_goals try rfl

def inst368 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+40),pc := s.pc+4}

theorem at_inst368 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 368) :
    Path engine os.profile a.b [observe a.b.entry 92 s] s (inst368 s) := by
  apply wrapperAt e.geometry (size os _) ⟨92,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨92,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 40 false from rfl]
  evaluateScalar inst368
  all_goals rw [BitVec.add_comm]
  all_goals try rfl

def inst372 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+48),pc := s.pc+4}

theorem at_inst372 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 372) :
    Path engine os.profile a.b [observe a.b.entry 93 s] s (inst372 s) := by
  apply wrapperAt e.geometry (size os _) ⟨93,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨93,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 48 false from rfl]
  evaluateScalar inst372
  all_goals rw [BitVec.add_comm]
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

def inst672 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+32) (reg s 1),pc := s.pc+4}

theorem at_inst672 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 672)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+32) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 168 s] s (inst672 s) := by
  apply wrapperAt e.geometry (size os _) ⟨168,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨168,by decide⟩ = .str .X64 (.gpr 1) (.Offset .sp 32) from rfl]
  change s.mem.canWrite (s.sp + 32#64) 8 = true at access
  evaluateScalar inst672
  all_goals try rfl

def inst676 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 8,pc := s.pc+4}

theorem at_inst676 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 676) :
    Path engine os.profile a.b [observe a.b.entry 169 s] s (inst676 s) := by
  apply wrapperAt e.geometry (size os _) ⟨169,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨169,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 2) 8 0 from rfl]
  evaluateScalar inst676
  all_goals try rfl

def inst680 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+40) (reg s 2),pc := s.pc+4}

theorem at_inst680 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 680)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+40) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 170 s] s (inst680 s) := by
  apply wrapperAt e.geometry (size os _) ⟨170,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨170,by decide⟩ = .str .X64 (.gpr 2) (.Offset .sp 40) from rfl]
  change s.mem.canWrite (s.sp + 40#64) 8 = true at access
  evaluateScalar inst680
  all_goals try rfl

def inst684 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+64) (reg s 0),pc := s.pc+4}

theorem at_inst684 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 684)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+64) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 171 s] s (inst684 s) := by
  apply wrapperAt e.geometry (size os _) ⟨171,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨171,by decide⟩ = .str .X64 (.gpr 0) (.Offset .sp 64) from rfl]
  change s.mem.canWrite (s.sp + 64#64) 8 = true at access
  evaluateScalar inst684
  all_goals try rfl

def inst688 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.sp+32),pc := s.pc+4}

theorem at_inst688 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 688) :
    Path engine os.profile a.b [observe a.b.entry 172 s] s (inst688 s) := by
  apply wrapperAt e.geometry (size os _) ⟨172,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨172,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) .sp 32 false from rfl]
  evaluateScalar inst688
  all_goals rw [BitVec.add_comm]
  all_goals try rfl

def inst692 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+40),pc := s.pc+4}

theorem at_inst692 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 692) :
    Path engine os.profile a.b [observe a.b.entry 173 s] s (inst692 s) := by
  apply wrapperAt e.geometry (size os _) ⟨173,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨173,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 40 false from rfl]
  evaluateScalar inst692
  all_goals rw [BitVec.add_comm]
  all_goals try rfl

def inst696 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+48),pc := s.pc+4}

theorem at_inst696 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 696) :
    Path engine os.profile a.b [observe a.b.entry 174 s] s (inst696 s) := by
  apply wrapperAt e.geometry (size os _) ⟨174,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨174,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 48 false from rfl]
  evaluateScalar inst696
  all_goals rw [BitVec.add_comm]
  all_goals try rfl

end Quic.FramesOut.ARM64
