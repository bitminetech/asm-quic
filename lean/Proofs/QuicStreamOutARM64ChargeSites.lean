import Proofs.QuicStreamOutCharge
import Proofs.QuicStreamOutARM64FreshStart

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

def inst1164 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 1 (s.mem.read64 (s.sp+8))).write 2 (s.mem.read64 (s.sp+8+8)),pc := s.pc+4}

theorem at_inst1164 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1164)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+8) 8 = true) (more : s.mem.canRead (s.sp+8+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 291 s] s (inst1164 s) := by
  apply wrapperAt e.geometry (size os _) ⟨291,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨291,by decide⟩ = .ldp .W64 false (.gpr 1) (.gpr 2) (.Offset .sp 8) from rfl]
  change s.mem.canRead (s.sp+8#64) 8 = true at access
  change s.mem.canRead (s.sp+8#64+8#64) 8 = true at more
  evaluateScalar inst1164
  all_goals try rfl

def inst1168 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 20+104)),pc := s.pc+4}

theorem at_inst1168 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1168)
    (access : s.mem.canRead (reg s 20+104) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 292 s] s (inst1168 s) := by
  apply wrapperAt e.geometry (size os _) ⟨292,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨292,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 104) from rfl]
  change s.mem.canRead (s.regs.read 20#5+104#64) 8 = true at access
  evaluateScalar inst1168
  all_goals try rfl

def inst1172 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (reg s 10+reg s 0),pc := s.pc+4}

theorem at_inst1172 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1172) :
    Path engine os.profile a.b [observe a.b.entry 293 s] s (inst1172 s) := by
  apply wrapperAt e.geometry (size os _) ⟨293,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨293,by decide⟩ = .addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst1172
  rw [BitVec.add_comm]

def inst1176 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 20+104) (reg s 10),pc := s.pc+4}

theorem at_inst1176 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1176)
    (access : s.mem.canWrite (reg s 20+104) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 294 s] s (inst1176 s) := by
  apply wrapperAt e.geometry (size os _) ⟨294,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨294,by decide⟩ = .str .X64 (.gpr 10) (.Offset (.gpr 20) 104) from rfl]
  change s.mem.canWrite (s.regs.read 20#5+104#64) 8 = true at access
  evaluateScalar inst1176
  all_goals try rfl

def inst1180 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 11 (s.mem.read64 (reg s 19+2120)),pc := s.pc+4}

theorem at_inst1180 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1180)
    (access : s.mem.canRead (reg s 19+2120) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 295 s] s (inst1180 s) := by
  apply wrapperAt e.geometry (size os _) ⟨295,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨295,by decide⟩ = .ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 19) 2120) from rfl]
  change s.mem.canRead (s.regs.read 19#5+2120#64) 8 = true at access
  evaluateScalar inst1180
  all_goals try rfl

def inst1184 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 11 (reg s 11+reg s 0),pc := s.pc+4}

theorem at_inst1184 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1184) :
    Path engine os.profile a.b [observe a.b.entry 296 s] s (inst1184 s) := by
  apply wrapperAt e.geometry (size os _) ⟨296,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨296,by decide⟩ = .addSubShift .W64 .ADD (.gpr 11) (.gpr 11) (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst1184
  rw [BitVec.add_comm]

def inst1188 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 19+2120) (reg s 11),pc := s.pc+4}

theorem at_inst1188 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1188)
    (access : s.mem.canWrite (reg s 19+2120) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 297 s] s (inst1188 s) := by
  apply wrapperAt e.geometry (size os _) ⟨297,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨297,by decide⟩ = .str .X64 (.gpr 11) (.Offset (.gpr 19) 2120) from rfl]
  change s.mem.canWrite (s.regs.read 19#5+2120#64) 8 = true at access
  evaluateScalar inst1188
  all_goals try rfl

def inst1192 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 0) (~~~(reg s 2)) true).2,pc := s.pc+4}

theorem at_inst1192 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1192) :
    Path engine os.profile a.b [observe a.b.entry 298 s] s (inst1192 s) := by
  apply wrapperAt e.geometry (size os _) ⟨298,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨298,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 0) (.gpr 2) .LSL 0 from rfl]
  evaluateScalar inst1192
  all_goals try rfl

def inst1196 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem at_inst1196 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1196) :
    Path engine os.profile a.b [observe a.b.entry 299 s] s (inst1196 s) := by
  apply wrapperAt e.geometry (size os _) ⟨299,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨299,by decide⟩ = .bCond .CC 20 from rfl]
  evaluateScalar inst1196
  all_goals try rfl

def inst1200 (s : Arm64.State) : Arm64.State :=
  if reg s 1 = 0 then {s with pc := s.pc+16} else {s with pc := s.pc+4}

theorem at_inst1200 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1200) :
    Path engine os.profile a.b [observe a.b.entry 300 s] s (inst1200 s) := by
  apply wrapperAt e.geometry (size os _) ⟨300,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨300,by decide⟩ = .cbz .W64 false (.gpr 1) 16 from rfl]
  evaluateScalar inst1200
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

def inst1204 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+48)),pc := s.pc+4}

theorem at_inst1204 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1204)
    (access : s.mem.canRead (reg s 20+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 301 s] s (inst1204 s) := by
  apply wrapperAt e.geometry (size os _) ⟨301,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨301,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 48) from rfl]
  change s.mem.canRead (s.regs.read 20+48) 8 = true at access
  simp at access
  evaluateScalar inst1204
  all_goals try rfl

def inst1208 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9 ||| 32),pc := s.pc+4}

theorem at_inst1208 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1208) :
    Path engine os.profile a.b [observe a.b.entry 302 s] s (inst1208 s) := by
  apply wrapperAt e.geometry (size os _) ⟨302,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨302,by decide⟩ = .logicalImm .W64 .ORR (.gpr 9) (.gpr 9) 32 from rfl]
  evaluateScalar inst1208
  all_goals try rfl

def inst1212 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 20+48) (reg s 9),pc := s.pc+4}

theorem at_inst1212 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1212)
    (access : s.mem.canWrite (reg s 20+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 303 s] s (inst1212 s) := by
  apply wrapperAt e.geometry (size os _) ⟨303,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨303,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 20) 48) from rfl]
  change s.mem.canWrite (s.regs.read 20+48) 8 = true at access
  simp at access
  evaluateScalar inst1212
  all_goals try rfl

end Quic.StreamOut.ARM64
