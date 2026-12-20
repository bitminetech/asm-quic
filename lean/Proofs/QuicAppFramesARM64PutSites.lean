import Proofs.QuicAppFramesARM64PutReturn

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

def inst360 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+224)),pc := s.pc+4}

theorem at_inst360 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 360)
    (access : s.mem.canRead (reg s 19+224) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 90 s] s (inst360 s) := by
  apply wrapperAt e.geometry (size os _) ⟨90,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨90,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 224) from rfl]
  change s.mem.canRead (s.regs.read 19+224) 8 = true at access
  simp at access
  evaluateScalar inst360
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst364 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp) (reg s 9),pc := s.pc+4}

theorem at_inst364 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 364)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 91 s] s (inst364 s) := by
  apply wrapperAt e.geometry (size os _) ⟨91,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨91,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 0) from rfl]
  evaluateScalar inst364
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst368 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.sp),pc := s.pc+4}

theorem at_inst368 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 368) :
    Path engine os.profile a.b [observe a.b.entry 92 s] s (inst368 s) := by
  apply wrapperAt e.geometry (size os _) ⟨92,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨92,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) .sp 0 false from rfl]
  evaluateScalar inst368
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst372 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+8),pc := s.pc+4}

theorem at_inst372 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 372) :
    Path engine os.profile a.b [observe a.b.entry 93 s] s (inst372 s) := by
  apply wrapperAt e.geometry (size os _) ⟨93,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨93,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 8 false from rfl]
  evaluateScalar inst372
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst376 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+16),pc := s.pc+4}

theorem at_inst376 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 376) :
    Path engine os.profile a.b [observe a.b.entry 94 s] s (inst376 s) := by
  apply wrapperAt e.geometry (size os _) ⟨94,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨94,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 16 false from rfl]
  evaluateScalar inst376
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst516 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+2128)),pc := s.pc+4}

theorem at_inst516 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 516)
    (access : s.mem.canRead (reg s 19+2128) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 129 s] s (inst516 s) := by
  apply wrapperAt e.geometry (size os _) ⟨129,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨129,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 2128) from rfl]
  change s.mem.canRead (s.regs.read 19+2128) 8 = true at access
  simp at access
  evaluateScalar inst516
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst520 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp) (reg s 9),pc := s.pc+4}

theorem at_inst520 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 520)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 130 s] s (inst520 s) := by
  apply wrapperAt e.geometry (size os _) ⟨130,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨130,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 0) from rfl]
  evaluateScalar inst520
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst524 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.sp),pc := s.pc+4}

theorem at_inst524 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 524) :
    Path engine os.profile a.b [observe a.b.entry 131 s] s (inst524 s) := by
  apply wrapperAt e.geometry (size os _) ⟨131,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨131,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) .sp 0 false from rfl]
  evaluateScalar inst524
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst528 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+8),pc := s.pc+4}

theorem at_inst528 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 528) :
    Path engine os.profile a.b [observe a.b.entry 132 s] s (inst528 s) := by
  apply wrapperAt e.geometry (size os _) ⟨132,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨132,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 8 false from rfl]
  evaluateScalar inst528
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst532 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+16),pc := s.pc+4}

theorem at_inst532 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 532) :
    Path engine os.profile a.b [observe a.b.entry 133 s] s (inst532 s) := by
  apply wrapperAt e.geometry (size os _) ⟨133,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨133,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 16 false from rfl]
  evaluateScalar inst532
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst676 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 19+2168)),pc := s.pc+4}

theorem at_inst676 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 676)
    (access : s.mem.canRead (reg s 19+2168) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 169 s] s (inst676 s) := by
  apply wrapperAt e.geometry (size os _) ⟨169,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨169,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 2168) from rfl]
  change s.mem.canRead (s.regs.read 19+2168) 8 = true at access
  simp at access
  evaluateScalar inst676
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst680 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp) (reg s 9),pc := s.pc+4}

theorem at_inst680 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 680)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 170 s] s (inst680 s) := by
  apply wrapperAt e.geometry (size os _) ⟨170,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨170,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 0) from rfl]
  evaluateScalar inst680
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst684 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.sp),pc := s.pc+4}

theorem at_inst684 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 684) :
    Path engine os.profile a.b [observe a.b.entry 171 s] s (inst684 s) := by
  apply wrapperAt e.geometry (size os _) ⟨171,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨171,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) .sp 0 false from rfl]
  evaluateScalar inst684
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst688 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+8),pc := s.pc+4}

theorem at_inst688 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 688) :
    Path engine os.profile a.b [observe a.b.entry 172 s] s (inst688 s) := by
  apply wrapperAt e.geometry (size os _) ⟨172,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨172,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 8 false from rfl]
  evaluateScalar inst688
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst692 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+16),pc := s.pc+4}

theorem at_inst692 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 692) :
    Path engine os.profile a.b [observe a.b.entry 173 s] s (inst692 s) := by
  apply wrapperAt e.geometry (size os _) ⟨173,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨173,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 16 false from rfl]
  evaluateScalar inst692
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

end Quic.AppFrames.ARM64
