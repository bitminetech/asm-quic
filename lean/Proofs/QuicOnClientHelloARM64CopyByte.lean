import Proofs.QuicOnClientHelloScratchCopy
import Proofs.QuicOnClientHelloARM64CopyAt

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

open Quic.TPRead (Wire)
open Quic.TPWrite.Registered (ByteWrite)
variable {q : Offers} {mark cur : Address} {payload xs : Wire} {i : Nat}

def inst1708 (s : Arm64.State) : Arm64.State :=
  if reg s 9 = 0 then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem at_inst1708 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1708) :
    Path engine os.profile a.b [observe a.b.entry 427 s] s (inst1708 s) := by
  apply wrapperAt e.geometry (size os _) ⟨427,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨427,by decide⟩ = .cbz .W64 false (.gpr 9) 20 from rfl]
  evaluateScalar inst1708
  all_goals try rfl

def inst1712 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 0 (reg s 0+1)).write 12 ((s.mem.read8 (reg s 0)).setWidth 64),pc := s.pc+4}

theorem at_inst1712 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1712)
    (access : s.mem.canRead (reg s 0) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 428 s] s (inst1712 s) := by
  apply wrapperAt e.geometry (size os _) ⟨428,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨428,by decide⟩ = .ldr .W32 .B8 false (.gpr 12) (.PostIndex (.gpr 0) 1) from rfl]
  simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64] at access
  evaluateScalar inst1712
  all_goals try rfl

def inst1716 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 11 (reg s 11+1),mem := s.mem.write8 (reg s 11) ((reg s 12).setWidth 8),pc := s.pc+4}

theorem at_inst1716 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1716)
    (access : s.mem.canWrite (reg s 11) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 429 s] s (inst1716 s) := by
  apply wrapperAt e.geometry (size os _) ⟨429,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨429,by decide⟩ = .str .B8 (.gpr 12) (.PostIndex (.gpr 11) 1) from rfl]
  simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64] at access
  evaluateScalar inst1716
  all_goals try rfl

def inst1720 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9-1),pc := s.pc+4}

theorem at_inst1720 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1720) :
    Path engine os.profile a.b [observe a.b.entry 430 s] s (inst1720 s) := by
  apply wrapperAt e.geometry (size os _) ⟨430,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨430,by decide⟩ = .addSubImm .W64 .SUB (.gpr 9) (.gpr 9) 1 false from rfl]
  evaluateScalar inst1720
  rw [← BitVec.add_assoc,BitVec.add_comm (1#64 + 18446744073709551614#64)]
  rfl

def inst1724 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+(-16)}

theorem at_inst1724 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1724) :
    Path engine os.profile a.b [observe a.b.entry 431 s] s (inst1724 s) := by
  apply wrapperAt e.geometry (size os _) ⟨431,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨431,by decide⟩ = .b (-16) from rfl]
  evaluateScalar inst1724
  all_goals try rfl

def inst1800 (s : Arm64.State) : Arm64.State :=
  if reg s 9 = 0 then {s with pc := s.pc+20} else {s with pc := s.pc+4}

theorem at_inst1800 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1800) :
    Path engine os.profile a.b [observe a.b.entry 450 s] s (inst1800 s) := by
  apply wrapperAt e.geometry (size os _) ⟨450,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨450,by decide⟩ = .cbz .W64 false (.gpr 9) 20 from rfl]
  evaluateScalar inst1800
  all_goals try rfl

def inst1804 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 0 (reg s 0+1)).write 12 ((s.mem.read8 (reg s 0)).setWidth 64),pc := s.pc+4}

theorem at_inst1804 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1804)
    (access : s.mem.canRead (reg s 0) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 451 s] s (inst1804 s) := by
  apply wrapperAt e.geometry (size os _) ⟨451,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨451,by decide⟩ = .ldr .W32 .B8 false (.gpr 12) (.PostIndex (.gpr 0) 1) from rfl]
  simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64] at access
  evaluateScalar inst1804
  all_goals try rfl

def inst1808 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 11 (reg s 11+1),mem := s.mem.write8 (reg s 11) ((reg s 12).setWidth 8),pc := s.pc+4}

theorem at_inst1808 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1808)
    (access : s.mem.canWrite (reg s 11) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry 452 s] s (inst1808 s) := by
  apply wrapperAt e.geometry (size os _) ⟨452,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨452,by decide⟩ = .str .B8 (.gpr 12) (.PostIndex (.gpr 11) 1) from rfl]
  simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64] at access
  evaluateScalar inst1808
  all_goals try rfl

def inst1812 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9-1),pc := s.pc+4}

theorem at_inst1812 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1812) :
    Path engine os.profile a.b [observe a.b.entry 453 s] s (inst1812 s) := by
  apply wrapperAt e.geometry (size os _) ⟨453,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨453,by decide⟩ = .addSubImm .W64 .SUB (.gpr 9) (.gpr 9) 1 false from rfl]
  evaluateScalar inst1812
  rw [← BitVec.add_assoc,BitVec.add_comm (1#64 + 18446744073709551614#64)]
  rfl

def inst1816 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+(-16)}

theorem at_inst1816 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1816) :
    Path engine os.profile a.b [observe a.b.entry 454 s] s (inst1816 s) := by
  apply wrapperAt e.geometry (size os _) ⟨454,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨454,by decide⟩ = .b (-16) from rfl]
  evaluateScalar inst1816
  all_goals try rfl

end Quic.OnClientHello.ARM64
