import Proofs.QuicPacketBuildARM64FramesBack
import Proofs.QuicPacketBuildARM64Epilogue
import Proofs.QuicPacketBuildDelivery

namespace Quic.PacketBuild.ARM64

open Arm64
open Quic.Baseline Quic.PacketBuild.Registered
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
  {s with regs := s.regs.write 9 (s.mem.read64 (s.sp+24)),pc := s.pc+4}

theorem at_inst508 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 508)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+24) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 127 s] s (inst508 s) := by
  apply wrapperAt e.geometry (size os _) ⟨127,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨127,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset .sp 24) from rfl]
  change s.mem.canRead (s.sp+24#64) 8 = true at access
  evaluateScalar inst508
  all_goals try rfl

def inst512 (s : Arm64.State) : Arm64.State :=
  if reg s 9 = 0 then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem at_inst512 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 512) :
    Path engine os.profile a.b [observe a.b.entry 128 s] s (inst512 s) := by
  apply wrapperAt e.geometry (size os _) ⟨128,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨128,by decide⟩ = .cbz .W64 false (.gpr 9) 20 from rfl]
  evaluateScalar inst512
  all_goals try rfl

def inst516 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 23+16) (reg s 9),pc := s.pc+4}

theorem at_inst516 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 516)
    (access : s.mem.canWrite (reg s 23+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 129 s] s (inst516 s) := by
  apply wrapperAt e.geometry (size os _) ⟨129,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨129,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 23) 16) from rfl]
  change s.mem.canWrite (s.regs.read 23#5+16#64) 8 = true at access
  evaluateScalar inst516
  all_goals try rfl

def inst520 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 26+8)),pc := s.pc+4}

theorem at_inst520 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 520)
    (access : s.mem.canRead (reg s 26+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 130 s] s (inst520 s) := by
  apply wrapperAt e.geometry (size os _) ⟨130,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨130,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 26) 8) from rfl]
  change s.mem.canRead (s.regs.read 26#5+8#64) 8 = true at access
  evaluateScalar inst520
  all_goals try rfl

def inst524 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9+1),pc := s.pc+4}

theorem at_inst524 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 524) :
    Path engine os.profile a.b [observe a.b.entry 131 s] s (inst524 s) := by
  apply wrapperAt e.geometry (size os _) ⟨131,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨131,by decide⟩ = .addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false from rfl]
  evaluateScalar inst524
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst528 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 26+8) (reg s 9),pc := s.pc+4}

theorem at_inst528 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 528)
    (access : s.mem.canWrite (reg s 26+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 132 s] s (inst528 s) := by
  apply wrapperAt e.geometry (size os _) ⟨132,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨132,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 26) 8) from rfl]
  change s.mem.canWrite (s.regs.read 26#5+8#64) 8 = true at access
  evaluateScalar inst528
  all_goals try rfl

def inst532 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 0,pc := s.pc+4}

theorem at_inst532 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 532) :
    Path engine os.profile a.b [observe a.b.entry 133 s] s (inst532 s) := by
  apply wrapperAt e.geometry (size os _) ⟨133,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨133,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 0 0 from rfl]
  evaluateScalar inst532
  all_goals try rfl

end Quic.PacketBuild.ARM64
