import Proofs.QuicStreamFrameARM64Varints

namespace Quic.StreamFrame.ARM64

open Arm64
open Quic.Baseline Quic.StreamFrame.Registered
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

def inst180 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (s.sp+8)),pc := s.pc+4}

theorem at_inst180 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 180)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 45 s] s (inst180 s) := by
  apply wrapperAt e.geometry (size os _) ⟨45,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨45,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset .sp 8) from rfl]
  change s.mem.canRead (s.sp+8#64) 8 = true at access
  evaluateScalar inst180
  all_goals try rfl

def inst184 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (s.sp+24)),pc := s.pc+4}

theorem at_inst184 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 184)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+24) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 46 s] s (inst184 s) := by
  apply wrapperAt e.geometry (size os _) ⟨46,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨46,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset .sp 24) from rfl]
  change s.mem.canRead (s.sp+24#64) 8 = true at access
  evaluateScalar inst184
  all_goals try rfl

def inst188 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 24 (reg s 9+reg s 10),pc := s.pc+4}

theorem at_inst188 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 188) :
    Path engine os.profile a.b [observe a.b.entry 47 s] s (inst188 s) := by
  apply wrapperAt e.geometry (size os _) ⟨47,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨47,by decide⟩ = .addSubShift .W64 .ADD (.gpr 24) (.gpr 9) (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst188
  rw [BitVec.add_comm]
  all_goals try rfl

def inst192 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 24 (reg s 24+3),pc := s.pc+4}

theorem at_inst192 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 192) :
    Path engine os.profile a.b [observe a.b.entry 48 s] s (inst192 s) := by
  apply wrapperAt e.geometry (size os _) ⟨48,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨48,by decide⟩ = .addSubImm .W64 .ADD (.gpr 24) (.gpr 24) 3 false from rfl]
  evaluateScalar inst192
  rw [BitVec.add_comm]
  all_goals try rfl

def inst196 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 9 (s.mem.read64 (reg s 22+48))).write 10 (s.mem.read64 (reg s 22+48+8)),pc := s.pc+4}

theorem at_inst196 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 196)
    (access : s.mem.canRead (reg s 22+48) 8 = true) (more : s.mem.canRead (reg s 22+48+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 49 s] s (inst196 s) := by
  apply wrapperAt e.geometry (size os _) ⟨49,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨49,by decide⟩ = .ldp .W64 false (.gpr 9) (.gpr 10) (.Offset (.gpr 22) 48) from rfl]
  change s.mem.canRead (s.regs.read 22#5+48#64) 8 = true at access
  change s.mem.canRead (s.regs.read 22#5+48#64+8#64) 8 = true at more
  evaluateScalar inst196
  all_goals try rfl

def inst200 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 11 (reg s 9 - reg s 24),pstate := (AddWithCarry64 (reg s 9) (~~~reg s 24) true).2,pc := s.pc+4}

theorem at_inst200 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 200) :
    Path engine os.profile a.b [observe a.b.entry 50 s] s (inst200 s) := by
  apply wrapperAt e.geometry (size os _) ⟨50,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨50,by decide⟩ = .addSubShift .W64 .SUBS (.gpr 11) (.gpr 9) (.gpr 24) .LSL 0 from rfl]
  evaluateScalar inst200
  have diff (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
    rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64),BitVec.add_comm (~~~y) x,BitVec.add_assoc]
  rw [diff]
  all_goals try rfl

def inst204 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+276} else {s with pc := s.pc+4}

theorem at_inst204 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 204) :
    Path engine os.profile a.b [observe a.b.entry 51 s] s (inst204 s) := by
  apply wrapperAt e.geometry (size os _) ⟨51,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨51,by decide⟩ = .bCond .CC 276 from rfl]
  evaluateScalar inst204
  all_goals try rfl

end Quic.StreamFrame.ARM64
