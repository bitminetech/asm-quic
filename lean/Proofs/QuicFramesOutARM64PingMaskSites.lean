import Proofs.QuicFramesOutARM64ThroughCrypto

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

def inst1136 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+72)),pc := s.pc+4}

theorem at_inst1136 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1136)
    (access : s.mem.canRead (reg s 19+72) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 284 s] s (inst1136 s) := by
  apply wrapperAt e.geometry (size os _) ⟨284,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨284,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 72) from rfl]
  change s.mem.canRead (s.regs.read 19#5+72#64) 8 = true at access
  evaluateScalar inst1136
  all_goals try rfl

def inst1140 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9 &&& 18446744073709543423),pc := s.pc+4}

theorem at_inst1140 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1140) :
    Path engine os.profile a.b [observe a.b.entry 285 s] s (inst1140 s) := by
  apply wrapperAt e.geometry (size os _) ⟨285,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨285,by decide⟩ = .logicalImm .W64 .AND (.gpr 9) (.gpr 9) 18446744073709543423 from rfl]
  evaluateScalar inst1140
  all_goals try rfl

def inst1144 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 19+72) (reg s 9),pc := s.pc+4}

theorem at_inst1144 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1144)
    (access : s.mem.canWrite (reg s 19+72) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 286 s] s (inst1144 s) := by
  apply wrapperAt e.geometry (size os _) ⟨286,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨286,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 19) 72) from rfl]
  change s.mem.canWrite (s.regs.read 19#5+72#64) 8 = true at access
  evaluateScalar inst1144
  all_goals try rfl

def inst1148 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 26)),pc := s.pc+4}

theorem at_inst1148 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1148)
    (access : s.mem.canRead (reg s 26) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 287 s] s (inst1148 s) := by
  apply wrapperAt e.geometry (size os _) ⟨287,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨287,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 26) 0) from rfl]
  change s.mem.canRead (s.regs.read 26#5) 8 = true at access
  evaluateScalar inst1148
  all_goals try rfl

def inst1152 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9 &&& 18446744073709551607),pc := s.pc+4}

theorem at_inst1152 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1152) :
    Path engine os.profile a.b [observe a.b.entry 288 s] s (inst1152 s) := by
  apply wrapperAt e.geometry (size os _) ⟨288,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨288,by decide⟩ = .logicalImm .W64 .AND (.gpr 9) (.gpr 9) 18446744073709551607 from rfl]
  evaluateScalar inst1152
  all_goals try rfl

def inst1156 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 26) (reg s 9),pc := s.pc+4}

theorem at_inst1156 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1156)
    (access : s.mem.canWrite (reg s 26) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 289 s] s (inst1156 s) := by
  apply wrapperAt e.geometry (size os _) ⟨289,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨289,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 26) 0) from rfl]
  change s.mem.canWrite (s.regs.read 26#5) 8 = true at access
  evaluateScalar inst1156
  all_goals try rfl

end Quic.FramesOut.ARM64
