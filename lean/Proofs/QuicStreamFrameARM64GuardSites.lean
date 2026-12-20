import Proofs.QuicStreamFrameARM64Blocked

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

def inst108 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 22)),pc := s.pc+4}

theorem at_inst108 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 108)
    (access : s.mem.canRead (reg s 22) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 27 s] s (inst108 s) := by
  apply wrapperAt e.geometry (size os _) ⟨27,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨27,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 0) from rfl]
  change s.mem.canRead (s.regs.read 22#5) 8 = true at access
  evaluateScalar inst108
  all_goals try rfl

def inst112 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9 >>> 48),pc := s.pc+4}

theorem at_inst112 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 112) :
    Path engine os.profile a.b [observe a.b.entry 28 s] s (inst112 s) := by
  apply wrapperAt e.geometry (size os _) ⟨28,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨28,by decide⟩ = .bitfield .W64 .UBFM (.gpr 9) (.gpr 9) 48 63 from rfl]
  evaluateScalar inst112
  all_goals try rfl

def inst116 (s : Arm64.State) : Arm64.State :=
  if reg s 9 ≠ 0 then {s with pc := s.pc+372} else {s with pc := s.pc+4}

theorem at_inst116 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 116) :
    Path engine os.profile a.b [observe a.b.entry 29 s] s (inst116 s) := by
  apply wrapperAt e.geometry (size os _) ⟨29,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨29,by decide⟩ = .cbz .W64 true (.gpr 9) 372 from rfl]
  evaluateScalar inst116
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

def inst120 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 9 (s.mem.read64 (reg s 22+8))).write 10 (s.mem.read64 (reg s 22+8+8)),pc := s.pc+4}

theorem at_inst120 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 120)
    (access : s.mem.canRead (reg s 22+8) 8 = true) (more : s.mem.canRead (reg s 22+8+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 30 s] s (inst120 s) := by
  apply wrapperAt e.geometry (size os _) ⟨30,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨30,by decide⟩ = .ldp .W64 false (.gpr 9) (.gpr 10) (.Offset (.gpr 22) 8) from rfl]
  change s.mem.canRead (s.regs.read 22+8) 8 = true at access
  change s.mem.canRead (s.regs.read 22#5+8#64+8#64) 8 = true at more
  simp at access
  evaluateScalar inst120
  all_goals try rfl

def inst124 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9 ||| reg s 10),pc := s.pc+4}

theorem at_inst124 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 124) :
    Path engine os.profile a.b [observe a.b.entry 31 s] s (inst124 s) := by
  apply wrapperAt e.geometry (size os _) ⟨31,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨31,by decide⟩ = .logicalShift .W64 .ORR (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst124
  all_goals try rfl

def inst128 (s : Arm64.State) : Arm64.State :=
  if reg s 9 = 0 then {s with pc := s.pc+340} else {s with pc := s.pc+4}

theorem at_inst128 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 128) :
    Path engine os.profile a.b [observe a.b.entry 32 s] s (inst128 s) := by
  apply wrapperAt e.geometry (size os _) ⟨32,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨32,by decide⟩ = .cbz .W64 false (.gpr 9) 340 from rfl]
  evaluateScalar inst128
  all_goals first | rfl | (split <;> simp_all)
  all_goals try rfl

end Quic.StreamFrame.ARM64
