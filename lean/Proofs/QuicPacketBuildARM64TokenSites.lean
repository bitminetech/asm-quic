import Proofs.QuicPacketBuildARM64SizeCopy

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

def inst332 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 24 (reg s 0),pc := s.pc+4}

theorem at_inst332 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 332) :
    Path engine os.profile a.b [observe a.b.entry 83 s] s (inst332 s) := by
  apply wrapperAt e.geometry (size os _) ⟨83,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨83,by decide⟩ = .logicalShift .W64 .ORR (.gpr 24) .xzr (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst332
  all_goals try rfl

def inst372 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 24 (reg s 0),pc := s.pc+4}

theorem at_inst372 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 372) :
    Path engine os.profile a.b [observe a.b.entry 93 s] s (inst372 s) := by
  apply wrapperAt e.geometry (size os _) ⟨93,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨93,by decide⟩ = .logicalShift .W64 .ORR (.gpr 24) .xzr (.gpr 0) .LSL 0 from rfl]
  evaluateScalar inst372
  all_goals try rfl

def inst336 (s : Arm64.State) : Arm64.State :=
  if reg s 25 = 0 then {s with pc := s.pc+40} else {s with pc := s.pc+4}

theorem at_inst336 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 336) :
    Path engine os.profile a.b [observe a.b.entry 84 s] s (inst336 s) := by
  apply wrapperAt e.geometry (size os _) ⟨84,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨84,by decide⟩ = .cbz .W64 false (.gpr 25) 40 from rfl]
  evaluateScalar inst336
  all_goals try rfl

def inst340 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.mem.read64 (reg s 19+328)),pc := s.pc+4}

theorem at_inst340 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 340)
    (access : s.mem.canRead (reg s 19+328) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 85 s] s (inst340 s) := by
  apply wrapperAt e.geometry (size os _) ⟨85,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨85,by decide⟩ = .ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 19) 328) from rfl]
  change s.mem.canRead (s.regs.read 19#5+328#64) 8 = true at access
  evaluateScalar inst340
  all_goals try rfl

def inst344 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 27+reg s 1),pc := s.pc+4}

theorem at_inst344 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 344) :
    Path engine os.profile a.b [observe a.b.entry 86 s] s (inst344 s) := by
  apply wrapperAt e.geometry (size os _) ⟨86,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨86,by decide⟩ = .addSubShift .W64 .ADD (.gpr 1) (.gpr 27) (.gpr 1) .LSL 0 from rfl]
  evaluateScalar inst344
  rw [BitVec.add_comm]
  all_goals try rfl

def inst348 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 25),pc := s.pc+4}

theorem at_inst348 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 348) :
    Path engine os.profile a.b [observe a.b.entry 87 s] s (inst348 s) := by
  apply wrapperAt e.geometry (size os _) ⟨87,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨87,by decide⟩ = .logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 25) .LSL 0 from rfl]
  evaluateScalar inst348
  all_goals try rfl

end Quic.PacketBuild.ARM64
