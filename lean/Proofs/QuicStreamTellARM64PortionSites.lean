import Proofs.QuicStreamTellARM64Inspect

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

def inst296 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 23 (reg s 0 &&& 18446744073709551608),pc := s.pc+4}

theorem at_inst296 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 296) :
    Path engine os.profile a.b [observe a.b.entry 74 s] s (inst296 s) := by
  apply wrapperAt e.geometry (size os _) ⟨74,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨74,by decide⟩ = .logicalImm .W64 .AND (.gpr 23) (.gpr 0) 18446744073709551608 from rfl]
  evaluateScalar inst296
  all_goals try rfl

def inst300 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 23 (reg s 23-32),pc := s.pc+4}

theorem at_inst300 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 300) :
    Path engine os.profile a.b [observe a.b.entry 75 s] s (inst300 s) := by
  apply wrapperAt e.geometry (size os _) ⟨75,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨75,by decide⟩ = .addSubImm .W64 .SUB (.gpr 23) (.gpr 23) 32 false from rfl]
  evaluateScalar inst300
  rw [← BitVec.add_assoc,BitVec.add_comm];rfl

def inst304 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 24 (s.mem.read64 (reg s 22+16)),pc := s.pc+4}

theorem at_inst304 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 304)
    (access : s.mem.canRead (reg s 22+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 76 s] s (inst304 s) := by
  apply wrapperAt e.geometry (size os _) ⟨76,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨76,by decide⟩ = .ldr .W64 .X64 false (.gpr 24) (.Offset (.gpr 22) 16) from rfl]
  change s.mem.canRead (s.regs.read 22+16) 8 = true at access
  simp at access
  evaluateScalar inst304
  all_goals try rfl

def inst308 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 24) (~~~(reg s 23)) true).2,pc := s.pc+4}

theorem at_inst308 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 308) :
    Path engine os.profile a.b [observe a.b.entry 77 s] s (inst308 s) := by
  apply wrapperAt e.geometry (size os _) ⟨77,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨77,by decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 24) (.gpr 23) .LSL 0 from rfl]
  evaluateScalar inst308
  all_goals try rfl

def inst312 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 24 (if ConditionHolds .LS s.pstate then reg s 24 else reg s 23),pc := s.pc+4}

theorem at_inst312 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 312) :
    Path engine os.profile a.b [observe a.b.entry 78 s] s (inst312 s) := by
  apply wrapperAt e.geometry (size os _) ⟨78,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨78,by decide⟩ = .condSelect .W64 .CSEL (.gpr 24) (.gpr 24) (.gpr 23) .LS from rfl]
  evaluateScalar inst312
  all_goals try rfl

def inst316 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 24+39),pc := s.pc+4}

theorem at_inst316 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 316) :
    Path engine os.profile a.b [observe a.b.entry 79 s] s (inst316 s) := by
  apply wrapperAt e.geometry (size os _) ⟨79,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨79,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) (.gpr 24) 39 false from rfl]
  evaluateScalar inst316
  rw [BitVec.add_comm]
  all_goals try rfl

def inst320 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 1 &&& 18446744073709551608),pc := s.pc+4}

theorem at_inst320 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 320) :
    Path engine os.profile a.b [observe a.b.entry 80 s] s (inst320 s) := by
  apply wrapperAt e.geometry (size os _) ⟨80,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨80,by decide⟩ = .logicalImm .W64 .AND (.gpr 1) (.gpr 1) 18446744073709551608 from rfl]
  evaluateScalar inst320
  all_goals try rfl

end Quic.StreamTell.ARM64
