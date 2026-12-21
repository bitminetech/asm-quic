import Proofs.QuicFrameAckARM64SaveFrame

namespace Quic.FrameAck.ARM64

open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execLogicalImm,execBitfield,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,Arm64.State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,extendVal,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,Arm64.State.readReg,Arm64.State.readReg64,Arm64.State.writeReg,
    Arm64.State.writeReg64,Arm64.State.setMem,Arm64.State.advancePC,Arm64.State.setPC,reg,Arm64.State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, *]))

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Arm64.State}

def inst84 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+4} else {s with pc := s.pc+532}

theorem at_inst84 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 84) :
    Path engine os.profile a.b [observe a.b.entry 21 s] s (inst84 s) := by
  apply wrapperAt e.geometry (size os _) ⟨21,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨21,by decide⟩ = .cbz .W64 true (.gpr 0) 532 from rfl]
  evaluateScalar inst84
  all_goals try rfl

def inst88 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 20 (s.mem.read64 (s.sp+216)),pc := s.pc+4}

theorem at_inst88 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 88)
    (al : s.spAligned = true)
    (lo : s.mem.canRead (s.sp+216) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 22 s] s (inst88 s) := by
  apply wrapperAt e.geometry (size os _) ⟨22,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨22,by decide⟩ = .ldr .W64 .X64 false (.gpr 20) (.Offset .sp 216) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo
  evaluateScalar inst88
  all_goals try rfl

def inst92 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 28+88)),pc := s.pc+4}

theorem at_inst92 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 92)
    (lo : s.mem.canRead (reg s 28+88) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 23 s] s (inst92 s) := by
  apply wrapperAt e.geometry (size os _) ⟨23,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨23,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 28) 88) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo
  evaluateScalar inst92
  all_goals try rfl

def inst96 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 20 (reg s 20+reg s 9),pc := s.pc+4}

theorem at_inst96 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 96) :
    Path engine os.profile a.b [observe a.b.entry 24 s] s (inst96 s) := by
  apply wrapperAt e.geometry (size os _) ⟨24,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨24,by decide⟩ = .addSubShift .W64 .ADD (.gpr 20) (.gpr 20) (.gpr 9) .LSL 0 from rfl]
  evaluateScalar inst96
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def inst100 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 22),pc := s.pc+4}

theorem at_inst100 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 100) :
    Path engine os.profile a.b [observe a.b.entry 25 s] s (inst100 s) := by
  apply wrapperAt e.geometry (size os _) ⟨25,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨25,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 22) .LSL 0 from rfl]
  evaluateScalar inst100
  all_goals try rfl

def inst104 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+160) (reg s 1),pc := s.pc+4}

theorem at_inst104 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 104)
    (al : s.spAligned = true)
    (lo : s.mem.canWrite (s.sp+160) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 26 s] s (inst104 s) := by
  apply wrapperAt e.geometry (size os _) ⟨26,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨26,by decide⟩ = .str .X64 (.gpr 1) (.Offset .sp 160) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo
  evaluateScalar inst104
  all_goals try rfl

def inst108 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.sp+160#64),pc := s.pc+4}

theorem at_inst108 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 108) :
    Path engine os.profile a.b [observe a.b.entry 27 s] s (inst108 s) := by
  apply wrapperAt e.geometry (size os _) ⟨27,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨27,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) .sp 160 false from rfl]
  evaluateScalar inst108
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def inst112 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+168#64),pc := s.pc+4}

theorem at_inst112 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 112) :
    Path engine os.profile a.b [observe a.b.entry 28 s] s (inst112 s) := by
  apply wrapperAt e.geometry (size os _) ⟨28,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨28,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 168 false from rfl]
  evaluateScalar inst112
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def inst120 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+168)),pc := s.pc+4}

theorem at_inst120 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 120)
    (al : s.spAligned = true)
    (lo : s.mem.canRead (s.sp+168) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 30 s] s (inst120 s) := by
  apply wrapperAt e.geometry (size os _) ⟨30,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨30,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 168) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo
  evaluateScalar inst120
  all_goals try rfl

def inst124 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 19+reg s 0),pc := s.pc+4}

theorem at_inst124 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 124) :
    Path engine os.profile a.b [observe a.b.entry 31 s] s (inst124 s) := by
  apply wrapperAt e.geometry (size os _) ⟨31,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨31,by decide⟩ = .addSubShift .W64 .ADD (.gpr 0) (.gpr 19) (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst124
  all_goals try rfl
  all_goals simp [BitVec.neg_eq_not_add,BitVec.add_comm] <;> congr 1 <;> ac_rfl

def inst128 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 0+8)),pc := s.pc+4}

theorem at_inst128 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 128)
    (lo : s.mem.canRead (reg s 0+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 32 s] s (inst128 s) := by
  apply wrapperAt e.geometry (size os _) ⟨32,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨32,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 0) 8) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo
  evaluateScalar inst128
  all_goals try rfl

def inst132 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 28+64)),pc := s.pc+4}

theorem at_inst132 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 132)
    (lo : s.mem.canRead (reg s 28+64) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 33 s] s (inst132 s) := by
  apply wrapperAt e.geometry (size os _) ⟨33,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨33,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 28) 64) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo
  evaluateScalar inst132
  all_goals try rfl

def inst136 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~reg s 10) true).2,pc := s.pc+4}

theorem at_inst136 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 136) :
    Path engine os.profile a.b [observe a.b.entry 34 s] s (inst136 s) := by
  apply wrapperAt e.geometry (size os _) ⟨34,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨34,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst136
  all_goals try rfl

def inst140 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+460} else {s with pc := s.pc+4}

theorem at_inst140 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 140) :
    Path engine os.profile a.b [observe a.b.entry 35 s] s (inst140 s) := by
  apply wrapperAt e.geometry (size os _) ⟨35,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨35,by decide⟩ = .bCond .CS 460 from rfl]
  evaluateScalar inst140
  all_goals try rfl

def inst144 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 24 (s.mem.read64 (reg s 28+80)),pc := s.pc+4}

theorem at_inst144 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 144)
    (lo : s.mem.canRead (reg s 28+80) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 36 s] s (inst144 s) := by
  apply wrapperAt e.geometry (size os _) ⟨36,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨36,by decide⟩ = .ldr .W64 .X64 false (.gpr 24) (.Offset (.gpr 28) 80) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo
  evaluateScalar inst144
  all_goals try rfl

def inst148 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 28+72)),pc := s.pc+4}

theorem at_inst148 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 148)
    (lo : s.mem.canRead (reg s 28+72) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 37 s] s (inst148 s) := by
  apply wrapperAt e.geometry (size os _) ⟨37,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨37,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 28) 72) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo
  evaluateScalar inst148
  all_goals try rfl

def inst152 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 19+2088)),pc := s.pc+4}

theorem at_inst152 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 152)
    (lo : s.mem.canRead (reg s 19+2088) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 38 s] s (inst152 s) := by
  apply wrapperAt e.geometry (size os _) ⟨38,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨38,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 19) 2088) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo
  evaluateScalar inst152
  all_goals try rfl

def inst156 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 11 (reg s 9 <<< ((reg s 10).toNat % 64)),pc := s.pc+4}

theorem at_inst156 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 156) :
    Path engine os.profile a.b [observe a.b.entry 39 s] s (inst156 s) := by
  apply wrapperAt e.geometry (size os _) ⟨39,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨39,by decide⟩ = .dataProc2 .W64 .LSLV (.gpr 11) (.gpr 9) (.gpr 10) from rfl]
  evaluateScalar inst156
  all_goals try rfl

def inst160 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 12 (reg s 11 >>> ((reg s 10).toNat % 64)),pc := s.pc+4}

theorem at_inst160 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 160) :
    Path engine os.profile a.b [observe a.b.entry 40 s] s (inst160 s) := by
  apply wrapperAt e.geometry (size os _) ⟨40,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨40,by decide⟩ = .dataProc2 .W64 .LSRV (.gpr 12) (.gpr 11) (.gpr 10) from rfl]
  evaluateScalar inst160
  all_goals try rfl

def inst164 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 12) (~~~reg s 9) true).2,pc := s.pc+4}

theorem at_inst164 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 164) :
    Path engine os.profile a.b [observe a.b.entry 41 s] s (inst164 s) := by
  apply wrapperAt e.geometry (size os _) ⟨41,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨41,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 9) .LSL 0 from rfl]
  evaluateScalar inst164
  all_goals try rfl

def inst168 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (if ConditionHolds .EQ s.pstate then reg s 11 else ~~~0#64),pc := s.pc+4}

theorem at_inst168 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 168) :
    Path engine os.profile a.b [observe a.b.entry 42 s] s (inst168 s) := by
  apply wrapperAt e.geometry (size os _) ⟨42,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨42,by decide⟩ = .condSelect .W64 .CSINV (.gpr 9) (.gpr 11) .xzr .EQ from rfl]
  evaluateScalar inst168
  all_goals try rfl

def inst172 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 28+88) (reg s 9),pc := s.pc+4}

theorem at_inst172 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 172)
    (lo : s.mem.canWrite (reg s 28+88) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 43 s] s (inst172 s) := by
  apply wrapperAt e.geometry (size os _) ⟨43,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨43,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 28) 88) from rfl]
  try simp [reg,Quic.HeapFree.ARM64.reg,Arm64.State.readReg64,BitVec.sub_eq_add_neg] at lo
  evaluateScalar inst172
  all_goals try rfl

def inst176 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 20),pc := s.pc+4}

theorem at_inst176 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 176) :
    Path engine os.profile a.b [observe a.b.entry 44 s] s (inst176 s) := by
  apply wrapperAt e.geometry (size os _) ⟨44,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨44,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0 from rfl]
  evaluateScalar inst176
  all_goals try rfl

def inst180 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 21),pc := s.pc+4}

theorem at_inst180 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 180) :
    Path engine os.profile a.b [observe a.b.entry 45 s] s (inst180 s) := by
  apply wrapperAt e.geometry (size os _) ⟨45,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨45,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 21) .LSL 0 from rfl]
  evaluateScalar inst180
  all_goals try rfl

end Quic.FrameAck.ARM64
