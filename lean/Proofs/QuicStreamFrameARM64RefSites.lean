import Proofs.QuicStreamFrameStaging
import Proofs.QuicStreamFrameARM64Finish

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

def inst400 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (2),pc := s.pc+4}

theorem at_inst400 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 400) :
    Path engine os.profile a.b [observe a.b.entry 100 s] s (inst400 s) := by
  apply wrapperAt e.geometry (size os _) ⟨100,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨100,by decide⟩ = .moveWide .W32 .MOVZ (.gpr 9) 2 0 from rfl]
  evaluateScalar inst400
  all_goals try rfl

def inst404 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write8 (s.sp+64) ((reg s 9).setWidth 8),pc := s.pc+4}

theorem at_inst404 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 404)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+64) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 101 s] s (inst404 s) := by
  apply wrapperAt e.geometry (size os _) ⟨101,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨101,by decide⟩ = .str .B8 (.gpr 9) (.Offset .sp 64) from rfl]
  change s.mem.canWrite (s.sp+64#64) 1 = true at access
  evaluateScalar inst404
  all_goals try rfl

def inst408 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write8 (s.sp+65) ((reg s 10).setWidth 8),pc := s.pc+4}

theorem at_inst408 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 408)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+65) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 102 s] s (inst408 s) := by
  apply wrapperAt e.geometry (size os _) ⟨102,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨102,by decide⟩ = .str .B8 (.gpr 10) (.Offset .sp 65) from rfl]
  change s.mem.canWrite (s.sp+65#64) 1 = true at access
  evaluateScalar inst408
  all_goals try rfl

def inst412 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 ((s.mem.read32 (reg s 20)).setWidth 64),pc := s.pc+4}

theorem at_inst412 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 412)
    (access : s.mem.canRead (reg s 20) 4 = true) :
    Path engine os.profile a.b [observe a.b.entry 103 s] s (inst412 s) := by
  apply wrapperAt e.geometry (size os _) ⟨103,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨103,by decide⟩ = .ldr .W32 .W32 false (.gpr 9) (.Offset (.gpr 20) 0) from rfl]
  change s.mem.canRead (s.regs.read 20#5) 4 = true at access
  evaluateScalar inst412
  all_goals try rfl

def inst416 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write16 (s.sp+66) ((reg s 9).setWidth 16),pc := s.pc+4}

theorem at_inst416 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 416)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+66) 2 = true) :
    Path engine os.profile a.b [observe a.b.entry 104 s] s (inst416 s) := by
  apply wrapperAt e.geometry (size os _) ⟨104,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨104,by decide⟩ = .str .H16 (.gpr 9) (.Offset .sp 66) from rfl]
  change s.mem.canWrite (s.sp+66#64) 2 = true at access
  evaluateScalar inst416
  all_goals try rfl

def inst420 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 ((s.mem.read32 (reg s 22+24)).setWidth 64),pc := s.pc+4}

theorem at_inst420 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 420)
    (access : s.mem.canRead (reg s 22+24) 4 = true) :
    Path engine os.profile a.b [observe a.b.entry 105 s] s (inst420 s) := by
  apply wrapperAt e.geometry (size os _) ⟨105,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨105,by decide⟩ = .ldr .W32 .W32 false (.gpr 9) (.Offset (.gpr 22) 24) from rfl]
  change s.mem.canRead (s.regs.read 22#5+24#64) 4 = true at access
  evaluateScalar inst420
  all_goals try rfl

def inst424 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write32 (s.sp+68) ((reg s 9).setWidth 32),pc := s.pc+4}

theorem at_inst424 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 424)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+68) 4 = true) :
    Path engine os.profile a.b [observe a.b.entry 106 s] s (inst424 s) := by
  apply wrapperAt e.geometry (size os _) ⟨106,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨106,by decide⟩ = .str .W32 (.gpr 9) (.Offset .sp 68) from rfl]
  change s.mem.canWrite (s.sp+68#64) 4 = true at access
  evaluateScalar inst424
  all_goals try rfl

def inst428 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 ((s.mem.read64 (reg s 22)).setWidth 64),pc := s.pc+4}

theorem at_inst428 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 428)
    (access : s.mem.canRead (reg s 22) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 107 s] s (inst428 s) := by
  apply wrapperAt e.geometry (size os _) ⟨107,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨107,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 0) from rfl]
  change s.mem.canRead (s.regs.read 22#5) 8 = true at access
  evaluateScalar inst428
  all_goals try rfl

def inst432 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9 ||| (reg s 26 <<< 48)),pc := s.pc+4}

theorem at_inst432 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 432) :
    Path engine os.profile a.b [observe a.b.entry 108 s] s (inst432 s) := by
  apply wrapperAt e.geometry (size os _) ⟨108,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨108,by decide⟩ = .logicalShift .W64 .ORR (.gpr 9) (.gpr 9) (.gpr 26) .LSL 48 from rfl]
  evaluateScalar inst432
  all_goals try rfl

def inst436 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+72) (reg s 9),pc := s.pc+4}

theorem at_inst436 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 436)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+72) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 109 s] s (inst436 s) := by
  apply wrapperAt e.geometry (size os _) ⟨109,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨109,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 72) from rfl]
  change s.mem.canWrite (s.sp+72#64) 8 = true at access
  evaluateScalar inst436
  all_goals try rfl

def inst440 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 23),pc := s.pc+4}

theorem at_inst440 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 440) :
    Path engine os.profile a.b [observe a.b.entry 110 s] s (inst440 s) := by
  apply wrapperAt e.geometry (size os _) ⟨110,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨110,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 23) .LSL 0 from rfl]
  evaluateScalar inst440
  all_goals try rfl

def inst444 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+64),pc := s.pc+4}

theorem at_inst444 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 444)
    (al : s.spAligned = true) :
    Path engine os.profile a.b [observe a.b.entry 111 s] s (inst444 s) := by
  apply wrapperAt e.geometry (size os _) ⟨111,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨111,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 64 false from rfl]
  evaluateScalar inst444
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst452 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 23+40),pc := s.pc+4}

theorem at_inst452 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 452) :
    Path engine os.profile a.b [observe a.b.entry 113 s] s (inst452 s) := by
  apply wrapperAt e.geometry (size os _) ⟨113,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨113,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) (.gpr 23) 40 false from rfl]
  evaluateScalar inst452
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

end Quic.StreamFrame.ARM64
