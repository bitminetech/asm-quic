import Proofs.QuicFramesOutARM64Prologue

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

def inst32 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 27 (reg s 0),pc := s.pc+4}

theorem at_inst32 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 32) :
    Path engine os.profile a.b [observe a.b.entry 8 s] s (inst32 s) := by
  apply wrapperAt e.geometry (size os _) ⟨8,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨8,by decide⟩ = .logicalShift .W64 .ORR (.gpr 27) .xzr (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst32
  all_goals try rfl

def inst36 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 19 (s.mem.read64 (reg s 1))).write 26 (s.mem.read64 (reg s 1+8)),pc := s.pc+4}

theorem at_inst36 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 36)
    (lo : s.mem.canRead (reg s 1) 8 = true) (hi : s.mem.canRead (reg s 1+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 9 s] s (inst36 s) := by
  apply wrapperAt e.geometry (size os _) ⟨9,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨9,by decide⟩ = .ldp .W64 false (.gpr 19) (.gpr 26) (.Offset (.gpr 1) 0) from rfl]
  change s.mem.canRead (s.regs.read 1#5) 8 = true at lo
  change s.mem.canRead (s.regs.read 1#5+8#64) 8 = true at hi
  evaluateScalar inst36
  all_goals try rfl

def inst40 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 19 (reg s 27+reg s 19),pc := s.pc+4}

theorem at_inst40 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 40) :
    Path engine os.profile a.b [observe a.b.entry 10 s] s (inst40 s) := by
  apply wrapperAt e.geometry (size os _) ⟨10,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨10,by decide⟩ = .addSubShift .W64 .ADD (.gpr 19) (.gpr 27) (.gpr 19) .LSL 0 from rfl]
  evaluateScalar inst40
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst44 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 26 (reg s 27+reg s 26),pc := s.pc+4}

theorem at_inst44 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 44) :
    Path engine os.profile a.b [observe a.b.entry 11 s] s (inst44 s) := by
  apply wrapperAt e.geometry (size os _) ⟨11,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨11,by decide⟩ = .addSubShift .W64 .ADD (.gpr 26) (.gpr 27) (.gpr 26) .LSL 0 from rfl]
  evaluateScalar inst44
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst48 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 23 (reg s 2),pc := s.pc+4}

theorem at_inst48 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 48) :
    Path engine os.profile a.b [observe a.b.entry 12 s] s (inst48 s) := by
  apply wrapperAt e.geometry (size os _) ⟨12,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨12,by decide⟩ = .logicalShift .W64 .ORR (.gpr 23) .xzr (.gpr 2) .LSL 0 from rfl]
  evaluateScalar inst48
  all_goals try rfl

def inst52 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 20 (s.mem.read64 (reg s 2+32)),pc := s.pc+4}

theorem at_inst52 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 52)
    (access : s.mem.canRead (reg s 2+32) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 13 s] s (inst52 s) := by
  apply wrapperAt e.geometry (size os _) ⟨13,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨13,by decide⟩ = .ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 2) 32) from rfl]
  change s.mem.canRead (s.regs.read 2#5+32#64) 8 = true at access
  evaluateScalar inst52
  all_goals try rfl

def inst56 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 1+16)),pc := s.pc+4}

theorem at_inst56 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 56)
    (access : s.mem.canRead (reg s 1+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 14 s] s (inst56 s) := by
  apply wrapperAt e.geometry (size os _) ⟨14,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨14,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 16) from rfl]
  change s.mem.canRead (s.regs.read 1#5+16#64) 8 = true at access
  evaluateScalar inst56
  all_goals try rfl

def inst60 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 3+reg s 9),pc := s.pc+4}

theorem at_inst60 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 60) :
    Path engine os.profile a.b [observe a.b.entry 15 s] s (inst60 s) := by
  apply wrapperAt e.geometry (size os _) ⟨15,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨15,by decide⟩ = .addSubShift .W64 .ADD (.gpr 21) (.gpr 3) (.gpr 9) .LSL 0 from rfl]
  evaluateScalar inst60
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst64 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 22 (reg s 3+1184),pc := s.pc+4}

theorem at_inst64 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 64) :
    Path engine os.profile a.b [observe a.b.entry 16 s] s (inst64 s) := by
  apply wrapperAt e.geometry (size os _) ⟨16,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨16,by decide⟩ = .addSubImm .W64 .ADD (.gpr 22) (.gpr 3) 1184 false from rfl]
  evaluateScalar inst64
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst68 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 24 (reg s 21),pc := s.pc+4}

theorem at_inst68 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 68) :
    Path engine os.profile a.b [observe a.b.entry 17 s] s (inst68 s) := by
  apply wrapperAt e.geometry (size os _) ⟨17,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨17,by decide⟩ = .logicalShift .W64 .ORR (.gpr 24) .xzr (.gpr 21) .LSL 0 from rfl]
  evaluateScalar inst68
  all_goals try rfl

def inst72 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 25 (reg s 4),pc := s.pc+4}

theorem at_inst72 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 72) :
    Path engine os.profile a.b [observe a.b.entry 18 s] s (inst72 s) := by
  apply wrapperAt e.geometry (size os _) ⟨18,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨18,by decide⟩ = .logicalShift .W64 .ORR (.gpr 25) .xzr (.gpr 4) .LSL 0 from rfl]
  evaluateScalar inst72
  all_goals try rfl

end Quic.FramesOut.ARM64
