import Proofs.QuicStreamTellARM64PublishHeap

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

def inst444 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 22+0)),pc := s.pc+4}

theorem at_inst444 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 444)
    (access : s.mem.canRead (reg s 22+0) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 111 s] s (inst444 s) := by
  apply wrapperAt e.geometry (size os _) ⟨111,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨111,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 0) from rfl]
  change s.mem.canRead (s.regs.read 22+0) 8 = true at access
  simp at access
  evaluateScalar inst444
  all_goals try rfl

def inst448 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 20+304) (reg s 9),pc := s.pc+4}

theorem at_inst448 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 448)
    (access : s.mem.canWrite (reg s 20+304) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 112 s] s (inst448 s) := by
  apply wrapperAt e.geometry (size os _) ⟨112,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨112,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 20) 304) from rfl]
  change s.mem.canWrite (s.regs.read 20+304) 8 = true at access
  simp at access
  evaluateScalar inst448
  all_goals try rfl

def inst452 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 21),pc := s.pc+4}

theorem at_inst452 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 452) :
    Path engine os.profile a.b [observe a.b.entry 113 s] s (inst452 s) := by
  apply wrapperAt e.geometry (size os _) ⟨113,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨113,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 21) .LSL 0 from rfl]
  evaluateScalar inst452
  all_goals try rfl

def inst456 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+112) (reg s 0),pc := s.pc+4}

theorem at_inst456 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 456)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+112) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 114 s] s (inst456 s) := by
  apply wrapperAt e.geometry (size os _) ⟨114,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨114,by decide⟩ = .str .X64 (.gpr 0) (.Offset .sp 112) from rfl]
  change s.mem.canWrite (s.sp+112#64) 8 = true at access
  evaluateScalar inst456
  all_goals try rfl

def inst460 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+112),pc := s.pc+4}

theorem at_inst460 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 460) :
    Path engine os.profile a.b [observe a.b.entry 115 s] s (inst460 s) := by
  apply wrapperAt e.geometry (size os _) ⟨115,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨115,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 112 false from rfl]
  evaluateScalar inst460
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst464 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 27),pc := s.pc+4}

theorem at_inst464 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 464) :
    Path engine os.profile a.b [observe a.b.entry 116 s] s (inst464 s) := by
  apply wrapperAt e.geometry (size os _) ⟨116,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨116,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 27) .LSL 0 from rfl]
  evaluateScalar inst464
  all_goals try rfl

def inst472 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+(-232)}

theorem at_inst472 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 472) :
    Path engine os.profile a.b [observe a.b.entry 118 s] s (inst472 s) := by
  apply wrapperAt e.geometry (size os _) ⟨118,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨118,by decide⟩ = .b (-232) from rfl]
  evaluateScalar inst472
  all_goals try rfl

end Quic.StreamTell.ARM64
