import Proofs.QuicStreamTellARM64ReceiveEntry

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

def inst240 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (s.mem.read64 (reg s 20+304)),pc := s.pc+4}

theorem at_inst240 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 240)
    (access : s.mem.canRead (reg s 20+304) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 60 s] s (inst240 s) := by
  apply wrapperAt e.geometry (size os _) ⟨60,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨60,by decide⟩ = .ldr .W64 .X64 false (.gpr 21) (.Offset (.gpr 20) 304) from rfl]
  change s.mem.canRead (s.regs.read 20+304) 8 = true at access
  simp at access
  evaluateScalar inst240
  all_goals try rfl

def inst244 (s : Arm64.State) : Arm64.State :=
  if reg s 21 = 0 then {s with pc := s.pc+284} else {s with pc := s.pc+4}

theorem at_inst244 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 244) :
    Path engine os.profile a.b [observe a.b.entry 61 s] s (inst244 s) := by
  apply wrapperAt e.geometry (size os _) ⟨61,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨61,by decide⟩ = .cbz .W64 false (.gpr 21) 284 from rfl]
  evaluateScalar inst244
  all_goals try rfl

def inst248 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 22 (reg s 27+reg s 21),pc := s.pc+4}

theorem at_inst248 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 248) :
    Path engine os.profile a.b [observe a.b.entry 62 s] s (inst248 s) := by
  apply wrapperAt e.geometry (size os _) ⟨62,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨62,by decide⟩ = .addSubShift .W64 .ADD (.gpr 22) (.gpr 27) (.gpr 21) .LSL 0 from rfl]
  evaluateScalar inst248
  rw [BitVec.add_comm]
  all_goals try rfl

def inst252 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 22+8)),pc := s.pc+4}

theorem at_inst252 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 252)
    (access : s.mem.canRead (reg s 22+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 63 s] s (inst252 s) := by
  apply wrapperAt e.geometry (size os _) ⟨63,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨63,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 8) from rfl]
  change s.mem.canRead (s.regs.read 22+8) 8 = true at access
  simp at access
  evaluateScalar inst252
  all_goals try rfl

def inst256 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 20+312)),pc := s.pc+4}

theorem at_inst256 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 256)
    (access : s.mem.canRead (reg s 20+312) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 64 s] s (inst256 s) := by
  apply wrapperAt e.geometry (size os _) ⟨64,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨64,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 312) from rfl]
  change s.mem.canRead (s.regs.read 20+312) 8 = true at access
  simp at access
  evaluateScalar inst256
  all_goals try rfl

def inst260 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~(reg s 10)) true).2,pc := s.pc+4}

theorem at_inst260 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 260) :
    Path engine os.profile a.b [observe a.b.entry 65 s] s (inst260 s) := by
  apply wrapperAt e.geometry (size os _) ⟨65,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨65,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst260
  all_goals try rfl

def inst264 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then {s with pc := s.pc+264} else {s with pc := s.pc+4}

theorem at_inst264 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 264) :
    Path engine os.profile a.b [observe a.b.entry 66 s] s (inst264 s) := by
  apply wrapperAt e.geometry (size os _) ⟨66,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨66,by decide⟩ = .bCond .NE 264 from rfl]
  evaluateScalar inst264
  all_goals try rfl

end Quic.StreamTell.ARM64
