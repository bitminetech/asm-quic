import Proofs.QuicOnClientHelloSelectKey
import Proofs.QuicOnClientHelloARM64KeyCompare

namespace Quic.OnClientHello.ARM64

open Arm64
open Quic.Baseline Quic.OnClientHello.Registered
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

def inst1600 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 24 (reg s 0),pc := s.pc+4}

theorem at_inst1600 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1600) :
    Path engine os.profile a.b [observe a.b.entry 400 s] s (inst1600 s) := by
  apply wrapperAt e.geometry (size os _) ⟨400,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨400,by decide⟩ = .logicalShift .W64 .ORR (.gpr 24) .xzr (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst1600
  all_goals try rfl

def inst1604 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 26 (reg s 9),pc := s.pc+4}

theorem at_inst1604 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1604) :
    Path engine os.profile a.b [observe a.b.entry 401 s] s (inst1604 s) := by
  apply wrapperAt e.geometry (size os _) ⟨401,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨401,by decide⟩ = .logicalShift .W64 .ORR (.gpr 26) .xzr (.gpr 9) .LSL 0 from rfl]
  evaluateScalar inst1604
  all_goals try rfl

def inst1608 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 23 (reg s 23 ||| 128),pc := s.pc+4}

theorem at_inst1608 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1608) :
    Path engine os.profile a.b [observe a.b.entry 402 s] s (inst1608 s) := by
  apply wrapperAt e.geometry (size os _) ⟨402,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨402,by decide⟩ = .logicalImm .W64 .ORR (.gpr 23) (.gpr 23) 128 from rfl]
  evaluateScalar inst1608
  all_goals try rfl

def inst1612 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+40}

theorem at_inst1612 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1612) :
    Path engine os.profile a.b [observe a.b.entry 403 s] s (inst1612 s) := by
  apply wrapperAt e.geometry (size os _) ⟨403,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨403,by decide⟩ = .b 40 from rfl]
  evaluateScalar inst1612
  all_goals try rfl

def inst1640 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 24 (reg s 0),pc := s.pc+4}

theorem at_inst1640 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1640) :
    Path engine os.profile a.b [observe a.b.entry 410 s] s (inst1640 s) := by
  apply wrapperAt e.geometry (size os _) ⟨410,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨410,by decide⟩ = .logicalShift .W64 .ORR (.gpr 24) .xzr (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst1640
  all_goals try rfl

def inst1644 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 26 (reg s 9),pc := s.pc+4}

theorem at_inst1644 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1644) :
    Path engine os.profile a.b [observe a.b.entry 411 s] s (inst1644 s) := by
  apply wrapperAt e.geometry (size os _) ⟨411,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨411,by decide⟩ = .logicalShift .W64 .ORR (.gpr 26) .xzr (.gpr 9) .LSL 0 from rfl]
  evaluateScalar inst1644
  all_goals try rfl

def inst1648 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 23 (reg s 23 ||| 128),pc := s.pc+4}

theorem at_inst1648 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1648) :
    Path engine os.profile a.b [observe a.b.entry 412 s] s (inst1648 s) := by
  apply wrapperAt e.geometry (size os _) ⟨412,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨412,by decide⟩ = .logicalImm .W64 .ORR (.gpr 23) (.gpr 23) 128 from rfl]
  evaluateScalar inst1648
  all_goals try rfl

def inst1652 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 10),pc := s.pc+4}

theorem at_inst1652 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1652) :
    Path engine os.profile a.b [observe a.b.entry 413 s] s (inst1652 s) := by
  apply wrapperAt e.geometry (size os _) ⟨413,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨413,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 10) .LSL 0 from rfl]
  evaluateScalar inst1652
  all_goals try rfl

def inst1656 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+(-264)}

theorem at_inst1656 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1656) :
    Path engine os.profile a.b [observe a.b.entry 414 s] s (inst1656 s) := by
  apply wrapperAt e.geometry (size os _) ⟨414,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨414,by decide⟩ = .b (-264) from rfl]
  evaluateScalar inst1656
  all_goals try rfl

end Quic.OnClientHello.ARM64
