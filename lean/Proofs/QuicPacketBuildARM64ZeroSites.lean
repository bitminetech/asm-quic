import Proofs.QuicPacketBuildARM64ThroughSpace

namespace Quic.PacketBuild.ARM64

open Arm64
open Quic.Baseline Quic.PacketBuild.Registered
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

def inst76 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+152)),pc := s.pc+4}

theorem at_inst76 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 76)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+152) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 19 s] s (inst76 s) := by
  apply wrapperAt e.geometry (size os _) ⟨19,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨19,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 152) from rfl]
  change s.mem.canRead (s.sp + 152#64) 8 = true at access
  evaluateScalar inst76
  all_goals try rfl

def inst80 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 19+reg s 0),pc := s.pc+4}

theorem at_inst80 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 80) :
    Path engine os.profile a.b [observe a.b.entry 20 s] s (inst80 s) := by
  apply wrapperAt e.geometry (size os _) ⟨20,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨20,by decide⟩ = .addSubShift .W64 .ADD (.gpr 0) (.gpr 19) (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst80
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst84 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 26 (reg s 0),pc := s.pc+4}

theorem at_inst84 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 84) :
    Path engine os.profile a.b [observe a.b.entry 21 s] s (inst84 s) := by
  apply wrapperAt e.geometry (size os _) ⟨21,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨21,by decide⟩ = .logicalShift .W64 .ORR (.gpr 26) .xzr (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst84
  all_goals try rfl

def inst88 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 23),pc := s.pc+4}

theorem at_inst88 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 88) :
    Path engine os.profile a.b [observe a.b.entry 22 s] s (inst88 s) := by
  apply wrapperAt e.geometry (size os _) ⟨22,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨22,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 23) .LSL 0 from rfl]
  evaluateScalar inst88
  all_goals try rfl

def inst92 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 160,pc := s.pc+4}

theorem at_inst92 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 92) :
    Path engine os.profile a.b [observe a.b.entry 23 s] s (inst92 s) := by
  apply wrapperAt e.geometry (size os _) ⟨23,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨23,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 1) 160 0 from rfl]
  evaluateScalar inst92
  all_goals try rfl

def inst96 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+160) (reg s 1),pc := s.pc+4}

theorem at_inst96 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 96)
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+160) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 24 s] s (inst96 s) := by
  apply wrapperAt e.geometry (size os _) ⟨24,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨24,by decide⟩ = .str .X64 (.gpr 1) (.Offset .sp 160) from rfl]
  change s.mem.canWrite (s.sp + 160#64) 8 = true at access
  evaluateScalar inst96
  all_goals try rfl

def inst100 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+160),pc := s.pc+4}

theorem at_inst100 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 100) :
    Path engine os.profile a.b [observe a.b.entry 25 s] s (inst100 s) := by
  apply wrapperAt e.geometry (size os _) ⟨25,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨25,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 160 false from rfl]
  evaluateScalar inst100
  all_goals try rw [BitVec.add_comm]
  all_goals try rfl

end Quic.PacketBuild.ARM64
