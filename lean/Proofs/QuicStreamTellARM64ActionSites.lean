import Proofs.QuicStreamTellARM64ActionBack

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

def inst128 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 6,pc := s.pc+4}

theorem at_inst128 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 128) :
    Path engine os.profile a.b [observe a.b.entry 32 s] s (inst128 s) := by
  apply wrapperAt e.geometry (size os _) ⟨32,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨32,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 6 0 from rfl]
  evaluateScalar inst128
  all_goals try rfl

def inst132 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 40,pc := s.pc+4}

theorem at_inst132 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 132) :
    Path engine os.profile a.b [observe a.b.entry 33 s] s (inst132 s) := by
  apply wrapperAt e.geometry (size os _) ⟨33,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨33,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 1) 40 0 from rfl]
  evaluateScalar inst132
  all_goals try rfl

def inst136 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.sp+128),pc := s.pc+4}

theorem at_inst136 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 136) :
    Path engine os.profile a.b [observe a.b.entry 34 s] s (inst136 s) := by
  apply wrapperAt e.geometry (size os _) ⟨34,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨34,by decide⟩ = .addSubImm .W64 .ADD (.gpr 9) .sp 128 false from rfl]
  evaluateScalar inst136
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst140 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (reg s 9) (reg s 0)).write64 (reg s 9+8) (reg s 1),pc := s.pc+4}

theorem at_inst140 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 140)
    (h0 : s.mem.canWrite (reg s 9) 8 = true) (h1 : s.mem.canWrite (reg s 9+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 35 s] s (inst140 s) := by
  apply wrapperAt e.geometry (size os _) ⟨35,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨35,by decide⟩ = .stp .W64 (.gpr 0) (.gpr 1) (.Offset (.gpr 9) 0) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar inst140
  all_goals try rfl

def inst144 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 28),pc := s.pc+4}

theorem at_inst144 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 144) :
    Path engine os.profile a.b [observe a.b.entry 36 s] s (inst144 s) := by
  apply wrapperAt e.geometry (size os _) ⟨36,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨36,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 28) .LSL 0 from rfl]
  evaluateScalar inst144
  all_goals try rfl

def inst148 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 9),pc := s.pc+4}

theorem at_inst148 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 148) :
    Path engine os.profile a.b [observe a.b.entry 37 s] s (inst148 s) := by
  apply wrapperAt e.geometry (size os _) ⟨37,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨37,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 9) .LSL 0 from rfl]
  evaluateScalar inst148
  all_goals try rfl

def inst152 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 9+16),pc := s.pc+4}

theorem at_inst152 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 152) :
    Path engine os.profile a.b [observe a.b.entry 38 s] s (inst152 s) := by
  apply wrapperAt e.geometry (size os _) ⟨38,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨38,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 9) 16 false from rfl]
  evaluateScalar inst152
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst324 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 7,pc := s.pc+4}

theorem at_inst324 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 324) :
    Path engine os.profile a.b [observe a.b.entry 81 s] s (inst324 s) := by
  apply wrapperAt e.geometry (size os _) ⟨81,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨81,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 7 0 from rfl]
  evaluateScalar inst324
  all_goals try rfl

def inst328 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.sp+128),pc := s.pc+4}

theorem at_inst328 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 328) :
    Path engine os.profile a.b [observe a.b.entry 82 s] s (inst328 s) := by
  apply wrapperAt e.geometry (size os _) ⟨82,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨82,by decide⟩ = .addSubImm .W64 .ADD (.gpr 9) .sp 128 false from rfl]
  evaluateScalar inst328
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst332 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (reg s 9) (reg s 0)).write64 (reg s 9+8) (reg s 1),pc := s.pc+4}

theorem at_inst332 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 332)
    (h0 : s.mem.canWrite (reg s 9) 8 = true) (h1 : s.mem.canWrite (reg s 9+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 83 s] s (inst332 s) := by
  apply wrapperAt e.geometry (size os _) ⟨83,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨83,by decide⟩ = .stp .W64 (.gpr 0) (.gpr 1) (.Offset (.gpr 9) 0) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar inst332
  all_goals try rfl

def inst336 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 28),pc := s.pc+4}

theorem at_inst336 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 336) :
    Path engine os.profile a.b [observe a.b.entry 84 s] s (inst336 s) := by
  apply wrapperAt e.geometry (size os _) ⟨84,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨84,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 28) .LSL 0 from rfl]
  evaluateScalar inst336
  all_goals try rfl

def inst340 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 9),pc := s.pc+4}

theorem at_inst340 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 340) :
    Path engine os.profile a.b [observe a.b.entry 85 s] s (inst340 s) := by
  apply wrapperAt e.geometry (size os _) ⟨85,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨85,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 9) .LSL 0 from rfl]
  evaluateScalar inst340
  all_goals try rfl

def inst344 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 9+16),pc := s.pc+4}

theorem at_inst344 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 344) :
    Path engine os.profile a.b [observe a.b.entry 86 s] s (inst344 s) := by
  apply wrapperAt e.geometry (size os _) ⟨86,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨86,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 9) 16 false from rfl]
  evaluateScalar inst344
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst588 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 8,pc := s.pc+4}

theorem at_inst588 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 588) :
    Path engine os.profile a.b [observe a.b.entry 147 s] s (inst588 s) := by
  apply wrapperAt e.geometry (size os _) ⟨147,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨147,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 8 0 from rfl]
  evaluateScalar inst588
  all_goals try rfl

def inst592 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 24,pc := s.pc+4}

theorem at_inst592 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 592) :
    Path engine os.profile a.b [observe a.b.entry 148 s] s (inst592 s) := by
  apply wrapperAt e.geometry (size os _) ⟨148,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨148,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 1) 24 0 from rfl]
  evaluateScalar inst592
  all_goals try rfl

def inst596 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.sp+128),pc := s.pc+4}

theorem at_inst596 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 596) :
    Path engine os.profile a.b [observe a.b.entry 149 s] s (inst596 s) := by
  apply wrapperAt e.geometry (size os _) ⟨149,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨149,by decide⟩ = .addSubImm .W64 .ADD (.gpr 9) .sp 128 false from rfl]
  evaluateScalar inst596
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst600 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (reg s 9) (reg s 0)).write64 (reg s 9+8) (reg s 1),pc := s.pc+4}

theorem at_inst600 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 600)
    (h0 : s.mem.canWrite (reg s 9) 8 = true) (h1 : s.mem.canWrite (reg s 9+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 150 s] s (inst600 s) := by
  apply wrapperAt e.geometry (size os _) ⟨150,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨150,by decide⟩ = .stp .W64 (.gpr 0) (.gpr 1) (.Offset (.gpr 9) 0) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar inst600
  all_goals try rfl

def inst604 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 28),pc := s.pc+4}

theorem at_inst604 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 604) :
    Path engine os.profile a.b [observe a.b.entry 151 s] s (inst604 s) := by
  apply wrapperAt e.geometry (size os _) ⟨151,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨151,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 28) .LSL 0 from rfl]
  evaluateScalar inst604
  all_goals try rfl

def inst608 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 9),pc := s.pc+4}

theorem at_inst608 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 608) :
    Path engine os.profile a.b [observe a.b.entry 152 s] s (inst608 s) := by
  apply wrapperAt e.geometry (size os _) ⟨152,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨152,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 9) .LSL 0 from rfl]
  evaluateScalar inst608
  all_goals try rfl

def inst612 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 9+16),pc := s.pc+4}

theorem at_inst612 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 612) :
    Path engine os.profile a.b [observe a.b.entry 153 s] s (inst612 s) := by
  apply wrapperAt e.geometry (size os _) ⟨153,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨153,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 9) 16 false from rfl]
  evaluateScalar inst612
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst708 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 9,pc := s.pc+4}

theorem at_inst708 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 708) :
    Path engine os.profile a.b [observe a.b.entry 177 s] s (inst708 s) := by
  apply wrapperAt e.geometry (size os _) ⟨177,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨177,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 9 0 from rfl]
  evaluateScalar inst708
  all_goals try rfl

def inst712 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 32,pc := s.pc+4}

theorem at_inst712 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 712) :
    Path engine os.profile a.b [observe a.b.entry 178 s] s (inst712 s) := by
  apply wrapperAt e.geometry (size os _) ⟨178,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨178,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 1) 32 0 from rfl]
  evaluateScalar inst712
  all_goals try rfl

def inst716 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.sp+128),pc := s.pc+4}

theorem at_inst716 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 716) :
    Path engine os.profile a.b [observe a.b.entry 179 s] s (inst716 s) := by
  apply wrapperAt e.geometry (size os _) ⟨179,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨179,by decide⟩ = .addSubImm .W64 .ADD (.gpr 9) .sp 128 false from rfl]
  evaluateScalar inst716
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst720 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (reg s 9) (reg s 0)).write64 (reg s 9+8) (reg s 1),pc := s.pc+4}

theorem at_inst720 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 720)
    (h0 : s.mem.canWrite (reg s 9) 8 = true) (h1 : s.mem.canWrite (reg s 9+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 180 s] s (inst720 s) := by
  apply wrapperAt e.geometry (size os _) ⟨180,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨180,by decide⟩ = .stp .W64 (.gpr 0) (.gpr 1) (.Offset (.gpr 9) 0) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar inst720
  all_goals try rfl

def inst724 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 28),pc := s.pc+4}

theorem at_inst724 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 724) :
    Path engine os.profile a.b [observe a.b.entry 181 s] s (inst724 s) := by
  apply wrapperAt e.geometry (size os _) ⟨181,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨181,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 28) .LSL 0 from rfl]
  evaluateScalar inst724
  all_goals try rfl

def inst728 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 9),pc := s.pc+4}

theorem at_inst728 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 728) :
    Path engine os.profile a.b [observe a.b.entry 182 s] s (inst728 s) := by
  apply wrapperAt e.geometry (size os _) ⟨182,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨182,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 9) .LSL 0 from rfl]
  evaluateScalar inst728
  all_goals try rfl

def inst732 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 9+16),pc := s.pc+4}

theorem at_inst732 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 732) :
    Path engine os.profile a.b [observe a.b.entry 183 s] s (inst732 s) := by
  apply wrapperAt e.geometry (size os _) ⟨183,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨183,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 9) 16 false from rfl]
  evaluateScalar inst732
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst840 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 10,pc := s.pc+4}

theorem at_inst840 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 840) :
    Path engine os.profile a.b [observe a.b.entry 210 s] s (inst840 s) := by
  apply wrapperAt e.geometry (size os _) ⟨210,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨210,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 10 0 from rfl]
  evaluateScalar inst840
  all_goals try rfl

def inst844 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 32,pc := s.pc+4}

theorem at_inst844 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 844) :
    Path engine os.profile a.b [observe a.b.entry 211 s] s (inst844 s) := by
  apply wrapperAt e.geometry (size os _) ⟨211,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨211,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 1) 32 0 from rfl]
  evaluateScalar inst844
  all_goals try rfl

def inst848 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.sp+128),pc := s.pc+4}

theorem at_inst848 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 848) :
    Path engine os.profile a.b [observe a.b.entry 212 s] s (inst848 s) := by
  apply wrapperAt e.geometry (size os _) ⟨212,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨212,by decide⟩ = .addSubImm .W64 .ADD (.gpr 9) .sp 128 false from rfl]
  evaluateScalar inst848
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

def inst852 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (reg s 9) (reg s 0)).write64 (reg s 9+8) (reg s 1),pc := s.pc+4}

theorem at_inst852 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 852)
    (h0 : s.mem.canWrite (reg s 9) 8 = true) (h1 : s.mem.canWrite (reg s 9+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 213 s] s (inst852 s) := by
  apply wrapperAt e.geometry (size os _) ⟨213,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨213,by decide⟩ = .stp .W64 (.gpr 0) (.gpr 1) (.Offset (.gpr 9) 0) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1
  evaluateScalar inst852
  all_goals try rfl

def inst856 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 28),pc := s.pc+4}

theorem at_inst856 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 856) :
    Path engine os.profile a.b [observe a.b.entry 214 s] s (inst856 s) := by
  apply wrapperAt e.geometry (size os _) ⟨214,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨214,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 28) .LSL 0 from rfl]
  evaluateScalar inst856
  all_goals try rfl

def inst860 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 9),pc := s.pc+4}

theorem at_inst860 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 860) :
    Path engine os.profile a.b [observe a.b.entry 215 s] s (inst860 s) := by
  apply wrapperAt e.geometry (size os _) ⟨215,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨215,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 9) .LSL 0 from rfl]
  evaluateScalar inst860
  all_goals try rfl

def inst864 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 9+16),pc := s.pc+4}

theorem at_inst864 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 864) :
    Path engine os.profile a.b [observe a.b.entry 216 s] s (inst864 s) := by
  apply wrapperAt e.geometry (size os _) ⟨216,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨216,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 9) 16 false from rfl]
  evaluateScalar inst864
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

end Quic.StreamTell.ARM64
