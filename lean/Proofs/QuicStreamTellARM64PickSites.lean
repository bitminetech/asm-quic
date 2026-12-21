import Proofs.QuicStreamTellARM64PublishStream
import Proofs.QuicStreamTellARM64Tag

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

def inst160 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+4} else {s with pc := s.pc+904}

theorem at_inst160 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 160) :
    Path engine os.profile a.b [observe a.b.entry 40 s] s (inst160 s) := by
  apply wrapperAt e.geometry (size os _) ⟨40,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨40,by decide⟩ = .cbz .W64 true (.gpr 0) 904 from rfl]
  evaluateScalar inst160
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

def inst164 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+144)),pc := s.pc+4}

theorem at_inst164 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 164)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+144) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 41 s] s (inst164 s) := by
  apply wrapperAt e.geometry (size os _) ⟨41,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨41,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 144) from rfl]
  change s.mem.canRead (s.sp + 144#64) 8 = true at access
  evaluateScalar inst164
  all_goals try rfl

def inst168 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 28+reg s 0),pc := s.pc+4}

theorem at_inst168 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 168) :
    Path engine os.profile a.b [observe a.b.entry 42 s] s (inst168 s) := by
  apply wrapperAt e.geometry (size os _) ⟨42,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨42,by decide⟩ = .addSubShift .W64 .ADD (.gpr 0) (.gpr 28) (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst168
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst172 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 0),pc := s.pc+4}

theorem at_inst172 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 172) :
    Path engine os.profile a.b [observe a.b.entry 43 s] s (inst172 s) := by
  apply wrapperAt e.geometry (size os _) ⟨43,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨43,by decide⟩ = .logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst172
  all_goals try rfl

def inst352 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+4} else {s with pc := s.pc+712}

theorem at_inst352 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 352) :
    Path engine os.profile a.b [observe a.b.entry 88 s] s (inst352 s) := by
  apply wrapperAt e.geometry (size os _) ⟨88,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨88,by decide⟩ = .cbz .W64 true (.gpr 0) 712 from rfl]
  evaluateScalar inst352
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

def inst356 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+144)),pc := s.pc+4}

theorem at_inst356 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 356)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+144) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 89 s] s (inst356 s) := by
  apply wrapperAt e.geometry (size os _) ⟨89,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨89,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 144) from rfl]
  change s.mem.canRead (s.sp + 144#64) 8 = true at access
  evaluateScalar inst356
  all_goals try rfl

def inst360 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 28+reg s 0),pc := s.pc+4}

theorem at_inst360 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 360) :
    Path engine os.profile a.b [observe a.b.entry 90 s] s (inst360 s) := by
  apply wrapperAt e.geometry (size os _) ⟨90,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨90,by decide⟩ = .addSubShift .W64 .ADD (.gpr 0) (.gpr 28) (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst360
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst364 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 25 (reg s 0),pc := s.pc+4}

theorem at_inst364 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 364) :
    Path engine os.profile a.b [observe a.b.entry 91 s] s (inst364 s) := by
  apply wrapperAt e.geometry (size os _) ⟨91,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨91,by decide⟩ = .logicalShift .W64 .ORR (.gpr 25) .xzr (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst364
  all_goals try rfl

def inst620 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+4} else {s with pc := s.pc+444}

theorem at_inst620 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 620) :
    Path engine os.profile a.b [observe a.b.entry 155 s] s (inst620 s) := by
  apply wrapperAt e.geometry (size os _) ⟨155,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨155,by decide⟩ = .cbz .W64 true (.gpr 0) 444 from rfl]
  evaluateScalar inst620
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

def inst624 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+144)),pc := s.pc+4}

theorem at_inst624 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 624)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+144) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 156 s] s (inst624 s) := by
  apply wrapperAt e.geometry (size os _) ⟨156,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨156,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 144) from rfl]
  change s.mem.canRead (s.sp + 144#64) 8 = true at access
  evaluateScalar inst624
  all_goals try rfl

def inst628 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 28+reg s 0),pc := s.pc+4}

theorem at_inst628 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 628) :
    Path engine os.profile a.b [observe a.b.entry 157 s] s (inst628 s) := by
  apply wrapperAt e.geometry (size os _) ⟨157,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨157,by decide⟩ = .addSubShift .W64 .ADD (.gpr 0) (.gpr 28) (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst628
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst632 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 0),pc := s.pc+4}

theorem at_inst632 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 632) :
    Path engine os.profile a.b [observe a.b.entry 158 s] s (inst632 s) := by
  apply wrapperAt e.geometry (size os _) ⟨158,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨158,by decide⟩ = .logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst632
  all_goals try rfl

def inst740 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+4} else {s with pc := s.pc+324}

theorem at_inst740 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 740) :
    Path engine os.profile a.b [observe a.b.entry 185 s] s (inst740 s) := by
  apply wrapperAt e.geometry (size os _) ⟨185,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨185,by decide⟩ = .cbz .W64 true (.gpr 0) 324 from rfl]
  evaluateScalar inst740
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

def inst744 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+144)),pc := s.pc+4}

theorem at_inst744 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 744)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+144) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 186 s] s (inst744 s) := by
  apply wrapperAt e.geometry (size os _) ⟨186,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨186,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 144) from rfl]
  change s.mem.canRead (s.sp + 144#64) 8 = true at access
  evaluateScalar inst744
  all_goals try rfl

def inst748 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 28+reg s 0),pc := s.pc+4}

theorem at_inst748 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 748) :
    Path engine os.profile a.b [observe a.b.entry 187 s] s (inst748 s) := by
  apply wrapperAt e.geometry (size os _) ⟨187,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨187,by decide⟩ = .addSubShift .W64 .ADD (.gpr 0) (.gpr 28) (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst748
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst752 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 0),pc := s.pc+4}

theorem at_inst752 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 752) :
    Path engine os.profile a.b [observe a.b.entry 188 s] s (inst752 s) := by
  apply wrapperAt e.geometry (size os _) ⟨188,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨188,by decide⟩ = .logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst752
  all_goals try rfl

def inst872 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+4} else {s with pc := s.pc+192}

theorem at_inst872 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 872) :
    Path engine os.profile a.b [observe a.b.entry 218 s] s (inst872 s) := by
  apply wrapperAt e.geometry (size os _) ⟨218,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨218,by decide⟩ = .cbz .W64 true (.gpr 0) 192 from rfl]
  evaluateScalar inst872
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

def inst876 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+144)),pc := s.pc+4}

theorem at_inst876 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 876)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+144) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 219 s] s (inst876 s) := by
  apply wrapperAt e.geometry (size os _) ⟨219,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨219,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 144) from rfl]
  change s.mem.canRead (s.sp + 144#64) 8 = true at access
  evaluateScalar inst876
  all_goals try rfl

def inst880 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 28+reg s 0),pc := s.pc+4}

theorem at_inst880 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 880) :
    Path engine os.profile a.b [observe a.b.entry 220 s] s (inst880 s) := by
  apply wrapperAt e.geometry (size os _) ⟨220,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨220,by decide⟩ = .addSubShift .W64 .ADD (.gpr 0) (.gpr 28) (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst880
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst884 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 0),pc := s.pc+4}

theorem at_inst884 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 884) :
    Path engine os.profile a.b [observe a.b.entry 221 s] s (inst884 s) := by
  apply wrapperAt e.geometry (size os _) ⟨221,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨221,by decide⟩ = .logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst884
  all_goals try rfl

end Quic.StreamTell.ARM64
