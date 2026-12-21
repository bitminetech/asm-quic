import Proofs.QuicFramesOutARM64ThroughLength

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

def inst772 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+16)),pc := s.pc+4}

theorem at_inst772 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 772)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 193 s] s (inst772 s) := by
  apply wrapperAt e.geometry (size os _) ⟨193,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨193,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 16) from rfl]
  change s.mem.canRead (s.sp+16#64) 8 = true at access
  evaluateScalar inst772
  all_goals try rfl

def inst776 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 ((s.mem.read8 (s.sp+8)).setWidth 64),pc := s.pc+4}

theorem at_inst776 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 776)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+8) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 194 s] s (inst776 s) := by
  apply wrapperAt e.geometry (size os _) ⟨194,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨194,by decide⟩ = .ldr .W32 .B8 false (.gpr 2) (.Offset .sp 8) from rfl]
  change s.mem.canRead (s.sp+8#64) 1 = true at access
  evaluateScalar inst776
  all_goals try rfl

def inst780 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write8 (reg s 0) ((reg s 2).setWidth 8),pc := s.pc+4}

theorem at_inst780 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 780)
    (access : s.mem.canWrite (reg s 0) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 195 s] s (inst780 s) := by
  apply wrapperAt e.geometry (size os _) ⟨195,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨195,by decide⟩ = .str .B8 (.gpr 2) (.Offset (.gpr 0) 0) from rfl]
  change s.mem.canWrite (s.regs.read 0#5) 1 = true at access
  evaluateScalar inst780
  all_goals try rfl

def inst784 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 ((s.mem.read8 (s.sp+9)).setWidth 64),pc := s.pc+4}

theorem at_inst784 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 784)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+9) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 196 s] s (inst784 s) := by
  apply wrapperAt e.geometry (size os _) ⟨196,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨196,by decide⟩ = .ldr .W32 .B8 false (.gpr 2) (.Offset .sp 9) from rfl]
  change s.mem.canRead (s.sp+9#64) 1 = true at access
  evaluateScalar inst784
  all_goals try rfl

def inst788 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write8 (reg s 0+1) ((reg s 2).setWidth 8),pc := s.pc+4}

theorem at_inst788 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 788)
    (access : s.mem.canWrite (reg s 0+1) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 197 s] s (inst788 s) := by
  apply wrapperAt e.geometry (size os _) ⟨197,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨197,by decide⟩ = .str .B8 (.gpr 2) (.Offset (.gpr 0) 1) from rfl]
  change s.mem.canWrite (s.regs.read 0#5+1#64) 1 = true at access
  evaluateScalar inst788
  all_goals try rfl

def inst792 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 0+2),pc := s.pc+4}

theorem at_inst792 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 792) :
    Path engine os.profile a.b [observe a.b.entry 198 s] s (inst792 s) := by
  apply wrapperAt e.geometry (size os _) ⟨198,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨198,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) (.gpr 0) 2 false from rfl]
  evaluateScalar inst792
  all_goals try simp [BitVec.add_comm]
  all_goals try rfl

end Quic.FramesOut.ARM64
