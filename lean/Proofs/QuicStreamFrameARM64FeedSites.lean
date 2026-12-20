import Proofs.QuicStreamFrameARM64Walk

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

def inst336 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 11 (s.sp+16),pc := s.pc+4}

theorem at_inst336 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 336) :
    Path engine os.profile a.b [observe a.b.entry 84 s] s (inst336 s) := by
  apply wrapperAt e.geometry (size os _) ⟨84,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨84,by decide⟩ = .addSubImm .W64 .ADD (.gpr 11) .sp 16 false from rfl]
  evaluateScalar inst336
  all_goals rw [BitVec.add_comm]
  all_goals try rfl

def inst340 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 12 (s.mem.read64 (s.sp+8)),pc := s.pc+4}

theorem at_inst340 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 340)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 85 s] s (inst340 s) := by
  apply wrapperAt e.geometry (size os _) ⟨85,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨85,by decide⟩ = .ldr .W64 .X64 false (.gpr 12) (.Offset .sp 8) from rfl]
  change s.mem.canRead (s.sp+8#64) 8 = true at access
  evaluateScalar inst340
  all_goals try rfl

def inst360 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 11 (s.sp+32),pc := s.pc+4}

theorem at_inst360 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 360) :
    Path engine os.profile a.b [observe a.b.entry 90 s] s (inst360 s) := by
  apply wrapperAt e.geometry (size os _) ⟨90,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨90,by decide⟩ = .addSubImm .W64 .ADD (.gpr 11) .sp 32 false from rfl]
  evaluateScalar inst360
  all_goals rw [BitVec.add_comm]
  all_goals try rfl

def inst364 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 12 (s.mem.read64 (s.sp+24)),pc := s.pc+4}

theorem at_inst364 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 364)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+24) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 91 s] s (inst364 s) := by
  apply wrapperAt e.geometry (size os _) ⟨91,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨91,by decide⟩ = .ldr .W64 .X64 false (.gpr 12) (.Offset .sp 24) from rfl]
  change s.mem.canRead (s.sp+24#64) 8 = true at access
  evaluateScalar inst364
  all_goals try rfl

end Quic.StreamFrame.ARM64
