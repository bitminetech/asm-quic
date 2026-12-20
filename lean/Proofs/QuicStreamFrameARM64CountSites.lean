import Proofs.QuicStreamFrameARM64Sized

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

def inst208 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 12 (s.mem.read64 (reg s 22+8))).write 26 (s.mem.read64 (reg s 22+8+8)),pc := s.pc+4}

theorem at_inst208 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 208)
    (access : s.mem.canRead (reg s 22+8) 8 = true) (more : s.mem.canRead (reg s 22+8+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 52 s] s (inst208 s) := by
  apply wrapperAt e.geometry (size os _) ⟨52,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨52,by decide⟩ = .ldp .W64 false (.gpr 12) (.gpr 26) (.Offset (.gpr 22) 8) from rfl]
  change s.mem.canRead (s.regs.read 22#5+8#64) 8 = true at access
  change s.mem.canRead (s.regs.read 22#5+8#64+8#64) 8 = true at more
  evaluateScalar inst208
  all_goals try rfl

def inst212 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 11) (~~~reg s 26) true).2,pc := s.pc+4}

theorem at_inst212 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 212) :
    Path engine os.profile a.b [observe a.b.entry 53 s] s (inst212 s) := by
  apply wrapperAt e.geometry (size os _) ⟨53,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨53,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 26) .LSL 0 from rfl]
  evaluateScalar inst212
  all_goals try rfl

def inst216 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+16} else {s with pc := s.pc+4}

theorem at_inst216 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 216) :
    Path engine os.profile a.b [observe a.b.entry 54 s] s (inst216 s) := by
  apply wrapperAt e.geometry (size os _) ⟨54,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨54,by decide⟩ = .bCond .CS 16 from rfl]
  evaluateScalar inst216
  all_goals try rfl

def inst220 (s : Arm64.State) : Arm64.State :=
  if reg s 11 = 0 then {s with pc := s.pc+260} else {s with pc := s.pc+4}

theorem at_inst220 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 220) :
    Path engine os.profile a.b [observe a.b.entry 55 s] s (inst220 s) := by
  apply wrapperAt e.geometry (size os _) ⟨55,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨55,by decide⟩ = .cbz .W64 false (.gpr 11) 260 from rfl]
  evaluateScalar inst220
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

def inst224 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 26 (reg s 11),pc := s.pc+4}

theorem at_inst224 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 224) :
    Path engine os.profile a.b [observe a.b.entry 56 s] s (inst224 s) := by
  apply wrapperAt e.geometry (size os _) ⟨56,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨56,by decide⟩ = .logicalShift .W64 .ORR (.gpr 26) .xzr (.gpr 11) .LSL 0 from rfl]
  evaluateScalar inst224
  all_goals try rfl

def inst228 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 12 0,pc := s.pc+4}

theorem at_inst228 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 228) :
    Path engine os.profile a.b [observe a.b.entry 57 s] s (inst228 s) := by
  apply wrapperAt e.geometry (size os _) ⟨57,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨57,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 12) 0 0 from rfl]
  evaluateScalar inst228
  all_goals try rfl

end Quic.StreamFrame.ARM64
