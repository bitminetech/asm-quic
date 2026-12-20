import Proofs.QuicStreamOutARM64Emit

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

def inst328 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+48)),pc := s.pc+4}

theorem at_inst328 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 328)
    (access : s.mem.canRead (reg s 20+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 82 s] s (inst328 s) := by
  apply wrapperAt e.geometry (size os _) ⟨82,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨82,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 48) from rfl]
  change s.mem.canRead (s.regs.read 20+48) 8 = true at access
  simp at access
  evaluateScalar inst328
  all_goals try rfl

def inst332 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9 &&& 18446744073709551103),pc := s.pc+4}

theorem at_inst332 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 332) :
    Path engine os.profile a.b [observe a.b.entry 83 s] s (inst332 s) := by
  apply wrapperAt e.geometry (size os _) ⟨83,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨83,by decide⟩ = .logicalImm .W64 .AND (.gpr 9) (.gpr 9) 18446744073709551103 from rfl]
  evaluateScalar inst332
  all_goals try rfl

def inst336 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 20+48) (reg s 9),pc := s.pc+4}

theorem at_inst336 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 336)
    (access : s.mem.canWrite (reg s 20+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 84 s] s (inst336 s) := by
  apply wrapperAt e.geometry (size os _) ⟨84,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨84,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 20) 48) from rfl]
  change s.mem.canWrite (s.regs.read 20+48) 8 = true at access
  simp at access
  evaluateScalar inst336
  all_goals try rfl

def inst544 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+48)),pc := s.pc+4}

theorem at_inst544 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 544)
    (access : s.mem.canRead (reg s 20+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 136 s] s (inst544 s) := by
  apply wrapperAt e.geometry (size os _) ⟨136,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨136,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 48) from rfl]
  change s.mem.canRead (s.regs.read 20+48) 8 = true at access
  simp at access
  evaluateScalar inst544
  all_goals try rfl

def inst548 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9 &&& 18446744073709550591),pc := s.pc+4}

theorem at_inst548 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 548) :
    Path engine os.profile a.b [observe a.b.entry 137 s] s (inst548 s) := by
  apply wrapperAt e.geometry (size os _) ⟨137,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨137,by decide⟩ = .logicalImm .W64 .AND (.gpr 9) (.gpr 9) 18446744073709550591 from rfl]
  evaluateScalar inst548
  all_goals try rfl

def inst552 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 20+48) (reg s 9),pc := s.pc+4}

theorem at_inst552 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 552)
    (access : s.mem.canWrite (reg s 20+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 138 s] s (inst552 s) := by
  apply wrapperAt e.geometry (size os _) ⟨138,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨138,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 20) 48) from rfl]
  change s.mem.canWrite (s.regs.read 20+48) 8 = true at access
  simp at access
  evaluateScalar inst552
  all_goals try rfl

def inst804 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 20+48)),pc := s.pc+4}

theorem at_inst804 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 804)
    (access : s.mem.canRead (reg s 20+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 201 s] s (inst804 s) := by
  apply wrapperAt e.geometry (size os _) ⟨201,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨201,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 48) from rfl]
  change s.mem.canRead (s.regs.read 20+48) 8 = true at access
  simp at access
  evaluateScalar inst804
  all_goals try rfl

def inst808 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9 &&& 18446744073709547519),pc := s.pc+4}

theorem at_inst808 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 808) :
    Path engine os.profile a.b [observe a.b.entry 202 s] s (inst808 s) := by
  apply wrapperAt e.geometry (size os _) ⟨202,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨202,by decide⟩ = .logicalImm .W64 .AND (.gpr 9) (.gpr 9) 18446744073709547519 from rfl]
  evaluateScalar inst808
  all_goals try rfl

def inst812 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 20+48) (reg s 9),pc := s.pc+4}

theorem at_inst812 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 812)
    (access : s.mem.canWrite (reg s 20+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 203 s] s (inst812 s) := by
  apply wrapperAt e.geometry (size os _) ⟨203,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨203,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 20) 48) from rfl]
  change s.mem.canWrite (s.regs.read 20+48) 8 = true at access
  simp at access
  evaluateScalar inst812
  all_goals try rfl

end Quic.StreamOut.ARM64
