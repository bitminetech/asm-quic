import Proofs.QuicOnEEScratchCopy
import Proofs.QuicOnEEARM64Parameters

namespace Quic.OnEE.ARM64

open Arm64
open Quic.Baseline Quic.OnEE.Registered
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

def inst344 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 s.sp (reg s 1),pc := s.pc+4}

theorem at_inst344 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 344)
    (al : s.spAligned = true) (access : s.mem.canWrite s.sp 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 86 s] s (inst344 s) := by
  apply wrapperAt e.geometry (size os _) ⟨86,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨86,by decide⟩ = .str .X64 (.gpr 1) (.Offset .sp 0) from rfl]
  evaluateScalar inst344
  all_goals try rfl

def inst348 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 1),pc := s.pc+4}

theorem at_inst348 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 348) :
    Path engine os.profile a.b [observe a.b.entry 87 s] s (inst348 s) := by
  apply wrapperAt e.geometry (size os _) ⟨87,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨87,by decide⟩ = .logicalShift .W64 .ORR (.gpr 9) .xzr (.gpr 1) .LSL 0 from rfl]
  evaluateScalar inst348
  all_goals try rfl

def inst352 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 8024,pc := s.pc+4}

theorem at_inst352 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 352) :
    Path engine os.profile a.b [observe a.b.entry 88 s] s (inst352 s) := by
  apply wrapperAt e.geometry (size os _) ⟨88,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨88,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 10) 8024 0 from rfl]
  evaluateScalar inst352
  all_goals try rfl

def inst356 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 8024,pc := s.pc+4}

theorem at_inst356 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 356) (imm : reg s 10 = 8024) :
    Path engine os.profile a.b [observe a.b.entry 89 s] s (inst356 s) := by
  apply wrapperAt e.geometry (size os _) ⟨89,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨89,by decide⟩ = .moveWide .W64 .MOVK (.gpr 10) 0 16 from rfl]
  change s.regs.read 10#5 = 8024#64 at imm
  evaluateScalar inst356
  all_goals try rfl

def inst360 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 8024,pc := s.pc+4}

theorem at_inst360 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 360) (imm : reg s 10 = 8024) :
    Path engine os.profile a.b [observe a.b.entry 90 s] s (inst360 s) := by
  apply wrapperAt e.geometry (size os _) ⟨90,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨90,by decide⟩ = .moveWide .W64 .MOVK (.gpr 10) 0 32 from rfl]
  change s.regs.read 10#5 = 8024#64 at imm
  evaluateScalar inst360
  all_goals try rfl

def inst364 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 8024,pc := s.pc+4}

theorem at_inst364 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 364) (imm : reg s 10 = 8024) :
    Path engine os.profile a.b [observe a.b.entry 91 s] s (inst364 s) := by
  apply wrapperAt e.geometry (size os _) ⟨91,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨91,by decide⟩ = .moveWide .W64 .MOVK (.gpr 10) 0 48 from rfl]
  change s.regs.read 10#5 = 8024#64 at imm
  evaluateScalar inst364
  all_goals try rfl

def inst368 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (reg s 28 + reg s 10),pc := s.pc+4}

theorem at_inst368 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 368) :
    Path engine os.profile a.b [observe a.b.entry 92 s] s (inst368 s) := by
  apply wrapperAt e.geometry (size os _) ⟨92,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨92,by decide⟩ = .addSubShift .W64 .ADD (.gpr 10) (.gpr 28) (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst368
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst372 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 11 (reg s 10),pc := s.pc+4}

theorem at_inst372 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 372) :
    Path engine os.profile a.b [observe a.b.entry 93 s] s (inst372 s) := by
  apply wrapperAt e.geometry (size os _) ⟨93,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨93,by decide⟩ = .logicalShift .W64 .ORR (.gpr 11) .xzr (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst372
  all_goals try rfl

def inst376 (s : Arm64.State) : Arm64.State :=
  if reg s 9 = 0 then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem at_inst376 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 376) :
    Path engine os.profile a.b [observe a.b.entry 94 s] s (inst376 s) := by
  apply wrapperAt e.geometry (size os _) ⟨94,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨94,by decide⟩ = .cbz .W64 false (.gpr 9) 20 from rfl]
  evaluateScalar inst376
  all_goals try rfl

def inst380 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 0 (reg s 0+1)).write 12 ((s.mem.read8 (reg s 0)).setWidth 64),pc := s.pc+4}

theorem at_inst380 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 380)
    (access : s.mem.canRead (reg s 0) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 95 s] s (inst380 s) := by
  apply wrapperAt e.geometry (size os _) ⟨95,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨95,by decide⟩ = .ldr .W32 .B8 false (.gpr 12) (.PostIndex (.gpr 0) 1) from rfl]
  simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64] at access
  evaluateScalar inst380
  all_goals try rfl

def inst384 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 11 (reg s 11+1),mem := s.mem.write8 (reg s 11) ((reg s 12).setWidth 8),pc := s.pc+4}

theorem at_inst384 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 384)
    (access : s.mem.canWrite (reg s 11) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 96 s] s (inst384 s) := by
  apply wrapperAt e.geometry (size os _) ⟨96,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨96,by decide⟩ = .str .B8 (.gpr 12) (.PostIndex (.gpr 11) 1) from rfl]
  simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64] at access
  evaluateScalar inst384
  all_goals try rfl

def inst388 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9-1),pc := s.pc+4}

theorem at_inst388 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 388) :
    Path engine os.profile a.b [observe a.b.entry 97 s] s (inst388 s) := by
  apply wrapperAt e.geometry (size os _) ⟨97,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨97,by decide⟩ = .addSubImm .W64 .SUB (.gpr 9) (.gpr 9) 1 false from rfl]
  evaluateScalar inst388
  rw [← BitVec.add_assoc,BitVec.add_comm (1#64 + 18446744073709551614#64)]
  rfl

def inst392 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+(-16)}

theorem at_inst392 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 392) :
    Path engine os.profile a.b [observe a.b.entry 98 s] s (inst392 s) := by
  apply wrapperAt e.geometry (size os _) ⟨98,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨98,by decide⟩ = .b (-16) from rfl]
  evaluateScalar inst392
  all_goals try rfl

end Quic.OnEE.ARM64
