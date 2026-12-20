import Proofs.QuicStreamFrameARM64ThroughLength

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

def inst268 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 22)),pc := s.pc+4}

theorem at_inst268 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 268)
    (access : s.mem.canRead (reg s 22) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 67 s] s (inst268 s) := by
  apply wrapperAt e.geometry (size os _) ⟨67,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨67,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 0) from rfl]
  change s.mem.canRead (s.regs.read 22#5) 8 = true at access
  evaluateScalar inst268
  all_goals try rfl

def inst272 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp+80) (reg s 9)).write64 (s.sp+80+8) (reg s 26),pc := s.pc+4}

theorem at_inst272 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 272)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+80) 8 = true)
    (hi : s.mem.canWrite (s.sp+80+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 68 s] s (inst272 s) := by
  apply wrapperAt e.geometry (size os _) ⟨68,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨68,by decide⟩ = .stp .W64 (.gpr 9) (.gpr 26) (.Offset .sp 80) from rfl]
  simp at lo
  simp at hi
  evaluateScalar inst272
  all_goals try rfl

def inst276 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 27)),pc := s.pc+4}

theorem at_inst276 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 276)
    (access : s.mem.canRead (reg s 27) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 69 s] s (inst276 s) := by
  apply wrapperAt e.geometry (size os _) ⟨69,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨69,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 27) 0) from rfl]
  change s.mem.canRead (s.regs.read 27#5) 8 = true at access
  evaluateScalar inst276
  all_goals try rfl

def inst280 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+96) (reg s 9),pc := s.pc+4}

theorem at_inst280 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 280)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+96) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 70 s] s (inst280 s) := by
  apply wrapperAt e.geometry (size os _) ⟨70,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨70,by decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 96) from rfl]
  simp at access
  evaluateScalar inst280
  all_goals try rfl

def inst284 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 20),pc := s.pc+4}

theorem at_inst284 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 284) :
    Path engine os.profile a.b [observe a.b.entry 71 s] s (inst284 s) := by
  apply wrapperAt e.geometry (size os _) ⟨71,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨71,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0 from rfl]
  evaluateScalar inst284
  all_goals try rfl

def inst288 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 27),pc := s.pc+4}

theorem at_inst288 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 288) :
    Path engine os.profile a.b [observe a.b.entry 72 s] s (inst288 s) := by
  apply wrapperAt e.geometry (size os _) ⟨72,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨72,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 27) .LSL 0 from rfl]
  evaluateScalar inst288
  all_goals try rfl

def inst292 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+80),pc := s.pc+4}

theorem at_inst292 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 292) :
    Path engine os.profile a.b [observe a.b.entry 73 s] s (inst292 s) := by
  apply wrapperAt e.geometry (size os _) ⟨73,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨73,by decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 80 false from rfl]
  evaluateScalar inst292
  rw [BitVec.add_comm]
  all_goals try rfl

def inst296 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 3 (s.sp+96),pc := s.pc+4}

theorem at_inst296 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 296) :
    Path engine os.profile a.b [observe a.b.entry 74 s] s (inst296 s) := by
  apply wrapperAt e.geometry (size os _) ⟨74,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨74,by decide⟩ = .addSubImm .W64 .ADD (.gpr 3) .sp 96 false from rfl]
  evaluateScalar inst296
  rw [BitVec.add_comm]
  all_goals try rfl

def inst300 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 4 (reg s 21),pc := s.pc+4}

theorem at_inst300 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 300) :
    Path engine os.profile a.b [observe a.b.entry 75 s] s (inst300 s) := by
  apply wrapperAt e.geometry (size os _) ⟨75,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨75,by decide⟩ = .logicalShift .W64 .ORR (.gpr 4) .xzr (.gpr 21) .LSL 0 from rfl]
  evaluateScalar inst300
  all_goals try rfl

end Quic.StreamFrame.ARM64
