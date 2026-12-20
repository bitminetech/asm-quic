import Proofs.QuicAppFramesARM64Fields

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

def inst148 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+72)),pc := s.pc+4}

theorem at_inst148 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 148)
    (access : s.mem.canRead (reg s 19+72) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 37 s] s (inst148 s) := by
  apply wrapperAt e.geometry (size os _) ⟨37,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨37,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 72) from rfl]
  change s.mem.canRead (s.regs.read 19+72) 8 = true at access
  simp at access
  evaluateScalar inst148
  all_goals try rfl

def inst152 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9 &&& 18446744073709551551),pc := s.pc+4}

theorem at_inst152 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 152) :
    Path engine os.profile a.b [observe a.b.entry 38 s] s (inst152 s) := by
  apply wrapperAt e.geometry (size os _) ⟨38,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨38,by decide⟩ = .logicalImm .W64 .AND (.gpr 9) (.gpr 9) 18446744073709551551 from rfl]
  evaluateScalar inst152
  all_goals try rfl

def inst156 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 19+72) (reg s 9),pc := s.pc+4}

theorem at_inst156 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 156)
    (access : s.mem.canWrite (reg s 19+72) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 39 s] s (inst156 s) := by
  apply wrapperAt e.geometry (size os _) ⟨39,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨39,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 19) 72) from rfl]
  change s.mem.canWrite (s.regs.read 19+72) 8 = true at access
  simp at access
  evaluateScalar inst156
  all_goals try rfl

def inst268 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+72)),pc := s.pc+4}

theorem at_inst268 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 268)
    (access : s.mem.canRead (reg s 19+72) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 67 s] s (inst268 s) := by
  apply wrapperAt e.geometry (size os _) ⟨67,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨67,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 72) from rfl]
  change s.mem.canRead (s.regs.read 19+72) 8 = true at access
  simp at access
  evaluateScalar inst268
  all_goals try rfl

def inst272 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9 &&& 18446744073709535231),pc := s.pc+4}

theorem at_inst272 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 272) :
    Path engine os.profile a.b [observe a.b.entry 68 s] s (inst272 s) := by
  apply wrapperAt e.geometry (size os _) ⟨68,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨68,by decide⟩ = .logicalImm .W64 .AND (.gpr 9) (.gpr 9) 18446744073709535231 from rfl]
  evaluateScalar inst272
  all_goals try rfl

def inst276 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 19+72) (reg s 9),pc := s.pc+4}

theorem at_inst276 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 276)
    (access : s.mem.canWrite (reg s 19+72) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 69 s] s (inst276 s) := by
  apply wrapperAt e.geometry (size os _) ⟨69,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨69,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 19) 72) from rfl]
  change s.mem.canWrite (s.regs.read 19+72) 8 = true at access
  simp at access
  evaluateScalar inst276
  all_goals try rfl

def inst564 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+72)),pc := s.pc+4}

theorem at_inst564 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 564)
    (access : s.mem.canRead (reg s 19+72) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 141 s] s (inst564 s) := by
  apply wrapperAt e.geometry (size os _) ⟨141,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨141,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 72) from rfl]
  change s.mem.canRead (s.regs.read 19+72) 8 = true at access
  simp at access
  evaluateScalar inst564
  all_goals try rfl

def inst568 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9 &&& 18446744073709551487),pc := s.pc+4}

theorem at_inst568 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 568) :
    Path engine os.profile a.b [observe a.b.entry 142 s] s (inst568 s) := by
  apply wrapperAt e.geometry (size os _) ⟨142,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨142,by decide⟩ = .logicalImm .W64 .AND (.gpr 9) (.gpr 9) 18446744073709551487 from rfl]
  evaluateScalar inst568
  all_goals try rfl

def inst572 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 19+72) (reg s 9),pc := s.pc+4}

theorem at_inst572 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 572)
    (access : s.mem.canWrite (reg s 19+72) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 143 s] s (inst572 s) := by
  apply wrapperAt e.geometry (size os _) ⟨143,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨143,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 19) 72) from rfl]
  change s.mem.canWrite (s.regs.read 19+72) 8 = true at access
  simp at access
  evaluateScalar inst572
  all_goals try rfl

def inst724 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+72)),pc := s.pc+4}

theorem at_inst724 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 724)
    (access : s.mem.canRead (reg s 19+72) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 181 s] s (inst724 s) := by
  apply wrapperAt e.geometry (size os _) ⟨181,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨181,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 72) from rfl]
  change s.mem.canRead (s.regs.read 19+72) 8 = true at access
  simp at access
  evaluateScalar inst724
  all_goals try rfl

def inst728 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9 &&& 18446744073709551359),pc := s.pc+4}

theorem at_inst728 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 728) :
    Path engine os.profile a.b [observe a.b.entry 182 s] s (inst728 s) := by
  apply wrapperAt e.geometry (size os _) ⟨182,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨182,by decide⟩ = .logicalImm .W64 .AND (.gpr 9) (.gpr 9) 18446744073709551359 from rfl]
  evaluateScalar inst728
  all_goals try rfl

def inst732 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 19+72) (reg s 9),pc := s.pc+4}

theorem at_inst732 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 732)
    (access : s.mem.canWrite (reg s 19+72) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 183 s] s (inst732 s) := by
  apply wrapperAt e.geometry (size os _) ⟨183,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨183,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 19) 72) from rfl]
  change s.mem.canWrite (s.regs.read 19+72) 8 = true at access
  simp at access
  evaluateScalar inst732
  all_goals try rfl

end Quic.AppFrames.ARM64
