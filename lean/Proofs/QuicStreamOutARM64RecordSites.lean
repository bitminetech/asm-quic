import Proofs.QuicStreamOutARM64Clear

namespace Quic.StreamOut.ARM64

open Arm64
open Quic.Baseline Quic.StreamOut.Registered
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

def inst340 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 7,pc := s.pc+4}

theorem at_inst340 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 340) :
    Path engine os.profile a.b [observe a.b.entry 85 s] s (inst340 s) := by
  apply wrapperAt e.geometry (size os _) ⟨85,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨85,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 7 0 from rfl]
  evaluateScalar inst340
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst344 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp+32) (reg s 9)).write64 (s.sp+32+8) (reg s 25),pc := s.pc+4}

theorem at_inst344 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 344)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+32) 8 = true)
    (hi : s.mem.canWrite (s.sp+32+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 86 s] s (inst344 s) := by
  apply wrapperAt e.geometry (size os _) ⟨86,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨86,by decide⟩ = .stp .W64 (.gpr 9) (.gpr 25) (.Offset .sp 32) from rfl]
  simp at lo
  simp at hi
  evaluateScalar inst344
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst348 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.sp+32),pc := s.pc+4}

theorem at_inst348 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 348) :
    Path engine os.profile a.b [observe a.b.entry 87 s] s (inst348 s) := by
  apply wrapperAt e.geometry (size os _) ⟨87,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨87,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) .sp 32 false from rfl]
  evaluateScalar inst348
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst352 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 20),pc := s.pc+4}

theorem at_inst352 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 352) :
    Path engine os.profile a.b [observe a.b.entry 88 s] s (inst352 s) := by
  apply wrapperAt e.geometry (size os _) ⟨88,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨88,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) (.gpr 20) 0 false from rfl]
  evaluateScalar inst352
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst356 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 0+8),pc := s.pc+4}

theorem at_inst356 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 356) :
    Path engine os.profile a.b [observe a.b.entry 89 s] s (inst356 s) := by
  apply wrapperAt e.geometry (size os _) ⟨89,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨89,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 0) 8 false from rfl]
  evaluateScalar inst356
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst360 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 3 (reg s 23),pc := s.pc+4}

theorem at_inst360 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 360) :
    Path engine os.profile a.b [observe a.b.entry 90 s] s (inst360 s) := by
  apply wrapperAt e.geometry (size os _) ⟨90,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨90,by decide⟩ = .logicalShift .W64 .ORR (.gpr 3) .xzr (.gpr 23) .LSL 0 from rfl]
  evaluateScalar inst360
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst556 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 8,pc := s.pc+4}

theorem at_inst556 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 556) :
    Path engine os.profile a.b [observe a.b.entry 139 s] s (inst556 s) := by
  apply wrapperAt e.geometry (size os _) ⟨139,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨139,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 8 0 from rfl]
  evaluateScalar inst556
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst560 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp+32) (reg s 9)).write64 (s.sp+32+8) (reg s 25),pc := s.pc+4}

theorem at_inst560 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 560)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+32) 8 = true)
    (hi : s.mem.canWrite (s.sp+32+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 140 s] s (inst560 s) := by
  apply wrapperAt e.geometry (size os _) ⟨140,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨140,by decide⟩ = .stp .W64 (.gpr 9) (.gpr 25) (.Offset .sp 32) from rfl]
  simp at lo
  simp at hi
  evaluateScalar inst560
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst564 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.sp+32),pc := s.pc+4}

theorem at_inst564 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 564) :
    Path engine os.profile a.b [observe a.b.entry 141 s] s (inst564 s) := by
  apply wrapperAt e.geometry (size os _) ⟨141,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨141,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) .sp 32 false from rfl]
  evaluateScalar inst564
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst568 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 20),pc := s.pc+4}

theorem at_inst568 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 568) :
    Path engine os.profile a.b [observe a.b.entry 142 s] s (inst568 s) := by
  apply wrapperAt e.geometry (size os _) ⟨142,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨142,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) (.gpr 20) 0 false from rfl]
  evaluateScalar inst568
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst572 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 0+8),pc := s.pc+4}

theorem at_inst572 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 572) :
    Path engine os.profile a.b [observe a.b.entry 143 s] s (inst572 s) := by
  apply wrapperAt e.geometry (size os _) ⟨143,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨143,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 0) 8 false from rfl]
  evaluateScalar inst572
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst576 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 3 (reg s 23),pc := s.pc+4}

theorem at_inst576 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 576) :
    Path engine os.profile a.b [observe a.b.entry 144 s] s (inst576 s) := by
  apply wrapperAt e.geometry (size os _) ⟨144,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨144,by decide⟩ = .logicalShift .W64 .ORR (.gpr 3) .xzr (.gpr 23) .LSL 0 from rfl]
  evaluateScalar inst576
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst768 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 4,pc := s.pc+4}

theorem at_inst768 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 768) :
    Path engine os.profile a.b [observe a.b.entry 192 s] s (inst768 s) := by
  apply wrapperAt e.geometry (size os _) ⟨192,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨192,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 4 0 from rfl]
  evaluateScalar inst768
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst772 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp+32) (reg s 9)).write64 (s.sp+32+8) (reg s 25),pc := s.pc+4}

theorem at_inst772 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 772)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+32) 8 = true)
    (hi : s.mem.canWrite (s.sp+32+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 193 s] s (inst772 s) := by
  apply wrapperAt e.geometry (size os _) ⟨193,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨193,by decide⟩ = .stp .W64 (.gpr 9) (.gpr 25) (.Offset .sp 32) from rfl]
  simp at lo
  simp at hi
  evaluateScalar inst772
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst776 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.sp+32),pc := s.pc+4}

theorem at_inst776 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 776) :
    Path engine os.profile a.b [observe a.b.entry 194 s] s (inst776 s) := by
  apply wrapperAt e.geometry (size os _) ⟨194,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨194,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) .sp 32 false from rfl]
  evaluateScalar inst776
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst780 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 20),pc := s.pc+4}

theorem at_inst780 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 780) :
    Path engine os.profile a.b [observe a.b.entry 195 s] s (inst780 s) := by
  apply wrapperAt e.geometry (size os _) ⟨195,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨195,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) (.gpr 20) 0 false from rfl]
  evaluateScalar inst780
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst784 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 0+8),pc := s.pc+4}

theorem at_inst784 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 784) :
    Path engine os.profile a.b [observe a.b.entry 196 s] s (inst784 s) := by
  apply wrapperAt e.geometry (size os _) ⟨196,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨196,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 0) 8 false from rfl]
  evaluateScalar inst784
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst788 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 3 (reg s 23),pc := s.pc+4}

theorem at_inst788 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 788) :
    Path engine os.profile a.b [observe a.b.entry 197 s] s (inst788 s) := by
  apply wrapperAt e.geometry (size os _) ⟨197,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨197,by decide⟩ = .logicalShift .W64 .ORR (.gpr 3) .xzr (.gpr 23) .LSL 0 from rfl]
  evaluateScalar inst788
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

end Quic.StreamOut.ARM64
