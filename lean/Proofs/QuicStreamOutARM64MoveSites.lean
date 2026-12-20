import Proofs.QuicStreamOutMoveLoss
import Proofs.QuicStreamOutARM64SelectLoss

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

def inst864 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+352} else {s with pc := s.pc+4}

theorem at_inst864 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 864) :
    Path engine os.profile a.b [observe a.b.entry 216 s] s (inst864 s) := by
  apply wrapperAt e.geometry (size os _) ⟨216,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨216,by decide⟩ = .cbz .W64 false (.gpr 0) 352 from rfl]
  evaluateScalar inst864
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

def inst868 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 10 (s.mem.read64 (reg s 20+136))).write 11 (s.mem.read64 (reg s 20+136+8)),pc := s.pc+4}

theorem at_inst868 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 868)
    (lo : s.mem.canRead (reg s 20+136) 8 = true) (hi : s.mem.canRead (reg s 20+136+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 217 s] s (inst868 s) := by
  apply wrapperAt e.geometry (size os _) ⟨217,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨217,by decide⟩ = .ldp .W64 false (.gpr 10) (.gpr 11) (.Offset (.gpr 20) 136) from rfl]
  change s.mem.canRead (s.regs.read 20#5+136#64) 8 = true at lo
  change s.mem.canRead (s.regs.read 20#5+136#64+8#64) 8 = true at hi
  evaluateScalar inst868
  all_goals try rfl

def inst872 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (reg s 10+reg s 0),pc := s.pc+4}

theorem at_inst872 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 872) :
    Path engine os.profile a.b [observe a.b.entry 218 s] s (inst872 s) := by
  apply wrapperAt e.geometry (size os _) ⟨218,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨218,by decide⟩ = .addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst872
  rw [BitVec.add_comm]
  all_goals try rfl

def inst876 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 20+136) (reg s 10),pc := s.pc+4}

theorem at_inst876 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 876)
    (access : s.mem.canWrite (reg s 20+136) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 219 s] s (inst876 s) := by
  apply wrapperAt e.geometry (size os _) ⟨219,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨219,by decide⟩ = .str .X64 (.gpr 10) (.Offset (.gpr 20) 136) from rfl]
  change s.mem.canWrite (s.regs.read 20#5+136#64) 8 = true at access
  evaluateScalar inst876
  all_goals try rfl

def inst880 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 10) (~~~(reg s 11)) true).2,pc := s.pc+4}

theorem at_inst880 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 880) :
    Path engine os.profile a.b [observe a.b.entry 220 s] s (inst880 s) := by
  apply wrapperAt e.geometry (size os _) ⟨220,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨220,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 11) .LSL 0 from rfl]
  evaluateScalar inst880
  all_goals try rfl

def inst884 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+(-56)} else {s with pc := s.pc+4}

theorem at_inst884 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 884) :
    Path engine os.profile a.b [observe a.b.entry 221 s] s (inst884 s) := by
  apply wrapperAt e.geometry (size os _) ⟨221,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨221,by decide⟩ = .bCond .CC (-56) from rfl]
  evaluateScalar inst884
  all_goals try rfl

end Quic.StreamOut.ARM64
