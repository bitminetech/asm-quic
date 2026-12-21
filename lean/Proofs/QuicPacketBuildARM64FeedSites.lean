import Proofs.QuicPacketBuildARM64Walk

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

def inst292 (s : Arm64.State) : Arm64.State :=
  if reg s 0 = 0 then {s with pc := s.pc+8} else {s with pc := s.pc+4}

theorem at_inst292 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 292) :
    Path engine os.profile a.b [observe a.b.entry 73 s] s (inst292 s) := by
  apply wrapperAt e.geometry (size os _) ⟨73,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨73,by decide⟩ = .cbz .W64 false (.gpr 0) 8 from rfl]
  evaluateScalar inst292
  all_goals try rfl

def inst300 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+32)),pc := s.pc+4}

theorem at_inst300 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 300)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+32) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 75 s] s (inst300 s) := by
  apply wrapperAt e.geometry (size os _) ⟨75,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨75,by decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 32) from rfl]
  change s.mem.canRead (s.sp+32#64) 8 = true at access
  evaluateScalar inst300
  all_goals rw [BitVec.add_comm]
  all_goals try rfl

def inst304 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+24),pc := s.pc+4}

theorem at_inst304 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 304) :
    Path engine os.profile a.b [observe a.b.entry 76 s] s (inst304 s) := by
  apply wrapperAt e.geometry (size os _) ⟨76,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨76,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 24 false from rfl]
  evaluateScalar inst304
  all_goals rw [BitVec.add_comm]
  all_goals try rfl

def inst308 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.mem.read64 (s.sp+16)),pc := s.pc+4}

theorem at_inst308 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 308)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 77 s] s (inst308 s) := by
  apply wrapperAt e.geometry (size os _) ⟨77,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨77,by decide⟩ = .ldr .W64 .X64 false (.gpr 2) (.Offset .sp 16) from rfl]
  change s.mem.canRead (s.sp+16#64) 8 = true at access
  evaluateScalar inst308
  all_goals rw [BitVec.add_comm]
  all_goals try rfl

def inst312 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 3 (reg s 0 + reg s 2),pc := s.pc+4}

theorem at_inst312 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 312) :
    Path engine os.profile a.b [observe a.b.entry 78 s] s (inst312 s) := by
  apply wrapperAt e.geometry (size os _) ⟨78,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨78,by decide⟩ = .addSubShift .W64 .ADD (.gpr 3) (.gpr 0) (.gpr 2) .LSL 0 from rfl]
  evaluateScalar inst312
  all_goals rw [BitVec.add_comm]
  all_goals try rfl

end Quic.PacketBuild.ARM64
