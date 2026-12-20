import Proofs.QuicStreamOutARM64ThroughWriter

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

def inst1136 (s : Arm64.State) : Arm64.State :=
  if reg s 0 ≠ 0 then {s with pc := s.pc+80} else {s with pc := s.pc+4}

theorem at_inst1136 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1136) :
    Path engine os.profile a.b [observe a.b.entry 284 s] s (inst1136 s) := by
  apply wrapperAt e.geometry (size os _) ⟨284,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨284,by decide⟩ = .cbz .W64 true (.gpr 0) 80 from rfl]
  evaluateScalar inst1136
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

def inst1140 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 0 (s.mem.read64 (s.sp+64))).write 1 (s.mem.read64 (s.sp+64+8)),pc := s.pc+4}

theorem at_inst1140 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1140)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+64) 8 = true) (more : s.mem.canRead (s.sp+64+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 285 s] s (inst1140 s) := by
  apply wrapperAt e.geometry (size os _) ⟨285,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨285,by decide⟩ = .ldp .W64 false (.gpr 0) (.gpr 1) (.Offset .sp 64) from rfl]
  change s.mem.canRead (s.sp+64#64) 8 = true at access
  change s.mem.canRead (s.sp+64#64+8#64) 8 = true at more
  evaluateScalar inst1140
  all_goals try rfl

def inst1144 (s : Arm64.State) : Arm64.State :=
  if reg s 1 = 0 then {s with pc := s.pc+72} else {s with pc := s.pc+4}

theorem at_inst1144 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1144) :
    Path engine os.profile a.b [observe a.b.entry 286 s] s (inst1144 s) := by
  apply wrapperAt e.geometry (size os _) ⟨286,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨286,by decide⟩ = .cbz .W64 false (.gpr 1) 72 from rfl]
  evaluateScalar inst1144
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

def inst1148 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 21 + reg s 1),pc := s.pc+4}

theorem at_inst1148 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1148) :
    Path engine os.profile a.b [observe a.b.entry 287 s] s (inst1148 s) := by
  apply wrapperAt e.geometry (size os _) ⟨287,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨287,by decide⟩ = .addSubShift .W64 .ADD (.gpr 21) (.gpr 21) (.gpr 1) .LSL 0 from rfl]
  evaluateScalar inst1148
  rw [BitVec.add_comm (s.regs.read 1#5)]
  all_goals try rfl

def inst1152 (s : Arm64.State) : Arm64.State :=
  if reg s 24 = 0 then {s with pc := s.pc+(-288)} else {s with pc := s.pc+4}

theorem at_inst1152 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1152) :
    Path engine os.profile a.b [observe a.b.entry 288 s] s (inst1152 s) := by
  apply wrapperAt e.geometry (size os _) ⟨288,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨288,by decide⟩ = .cbz .W64 false (.gpr 24) (-288) from rfl]
  evaluateScalar inst1152
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

def inst1156 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 24) (~~~(1#64)) true).2,pc := s.pc+4}

theorem at_inst1156 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1156) :
    Path engine os.profile a.b [observe a.b.entry 289 s] s (inst1156 s) := by
  apply wrapperAt e.geometry (size os _) ⟨289,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨289,by decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 24) 1 false from rfl]
  evaluateScalar inst1156
  all_goals try rfl

def inst1160 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+(-204)} else {s with pc := s.pc+4}

theorem at_inst1160 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1160) :
    Path engine os.profile a.b [observe a.b.entry 290 s] s (inst1160 s) := by
  apply wrapperAt e.geometry (size os _) ⟨290,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨290,by decide⟩ = .bCond .EQ (-204) from rfl]
  evaluateScalar inst1160
  all_goals try rfl

end Quic.StreamOut.ARM64
