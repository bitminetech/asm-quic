import Proofs.QuicAppFramesARM64Clear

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

def inst252 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 27,pc := s.pc+4}

theorem at_inst252 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 252) :
    Path engine os.profile a.b [observe a.b.entry 63 s] s (inst252 s) := by
  apply wrapperAt e.geometry (size os _) ⟨63,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨63,by decide⟩ = .moveWide .W32 .MOVZ (.gpr 9) 27 0 from rfl]
  evaluateScalar inst252
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst256 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 21+1),mem := s.mem.write8 (reg s 21) ((reg s 9).setWidth 8),pc := s.pc+4}

theorem at_inst256 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 256)
    (access : s.mem.canWrite (reg s 21) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 64 s] s (inst256 s) := by
  apply wrapperAt e.geometry (size os _) ⟨64,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨64,by decide⟩ = .str .B8 (.gpr 9) (.PostIndex (.gpr 21) 1) from rfl]
  change s.mem.canWrite (s.regs.read 21#5) 1 = true at access
  evaluateScalar inst256
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst260 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+2376)),pc := s.pc+4}

theorem at_inst260 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 260)
    (access : s.mem.canRead (reg s 19+2376) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 65 s] s (inst260 s) := by
  apply wrapperAt e.geometry (size os _) ⟨65,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨65,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 2376) from rfl]
  change s.mem.canRead (s.regs.read 19+2376) 8 = true at access
  simp at access
  evaluateScalar inst260
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst264 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 21+8),mem := s.mem.write64 (reg s 21) (reg s 9),pc := s.pc+4}

theorem at_inst264 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 264)
    (access : s.mem.canWrite (reg s 21) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 66 s] s (inst264 s) := by
  apply wrapperAt e.geometry (size os _) ⟨66,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨66,by decide⟩ = .str .X64 (.gpr 9) (.PostIndex (.gpr 21) 8) from rfl]
  change s.mem.canWrite (s.regs.read 21#5) 8 = true at access
  evaluateScalar inst264
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

end Quic.AppFrames.ARM64
