import Proofs.QuicFramesOutARM64CheckCrypto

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

def inst632 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 26+384)),pc := s.pc+4}

theorem at_inst632 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 632)
    (access : s.mem.canRead (reg s 26+384) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 158 s] s (inst632 s) := by
  apply wrapperAt e.geometry (size os _) ⟨158,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨158,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 26) 384) from rfl]
  change s.mem.canRead (s.regs.read 26#5+384#64) 8 = true at access
  evaluateScalar inst632
  all_goals try rfl

def inst636 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (reg s 26+376)),pc := s.pc+4}

theorem at_inst636 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 636)
    (access : s.mem.canRead (reg s 26+376) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 159 s] s (inst636 s) := by
  apply wrapperAt e.geometry (size os _) ⟨159,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨159,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 26) 376) from rfl]
  change s.mem.canRead (s.regs.read 26#5+376#64) 8 = true at access
  evaluateScalar inst636
  all_goals try rfl

def inst640 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 12 (reg s 10-reg s 9),pc := s.pc+4}

theorem at_inst640 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 640) :
    Path engine os.profile a.b [observe a.b.entry 160 s] s (inst640 s) := by
  apply wrapperAt e.geometry (size os _) ⟨160,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨160,by decide⟩ = .addSubShift .W64 .SUB (.gpr 12) (.gpr 10) (.gpr 9) .LSL 0 from rfl]
  evaluateScalar inst640
  have diff (x y : Address) : 1#64 + (~~~y + x) = x + -y := by
    rw [BitVec.neg_eq_not_add,BitVec.add_comm (1#64),BitVec.add_comm (~~~y) x,BitVec.add_assoc]
  rw [diff]
  all_goals try rfl

def inst644 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 12) (~~~(reg s 11)) true).2,pc := s.pc+4}

theorem at_inst644 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 644) :
    Path engine os.profile a.b [observe a.b.entry 161 s] s (inst644 s) := by
  apply wrapperAt e.geometry (size os _) ⟨161,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨161,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 11) .LSL 0 from rfl]
  evaluateScalar inst644
  all_goals try rfl

def inst648 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 12 (if ConditionHolds .LS s.pstate then reg s 12 else reg s 11),pc := s.pc+4}

theorem at_inst648 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 648) :
    Path engine os.profile a.b [observe a.b.entry 162 s] s (inst648 s) := by
  apply wrapperAt e.geometry (size os _) ⟨162,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨162,by decide⟩ = .condSelect .W64 .CSEL (.gpr 12) (.gpr 12) (.gpr 11) .LS from rfl]
  evaluateScalar inst648
  all_goals try rfl

end Quic.FramesOut.ARM64
