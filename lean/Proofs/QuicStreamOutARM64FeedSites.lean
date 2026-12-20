import Proofs.QuicStreamOutARM64Walk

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

def inst208 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (s.sp+16)),pc := s.pc+4}

theorem at_inst208 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 208)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 52 s] s (inst208 s) := by
  apply wrapperAt e.geometry (size os _) ⟨52,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨52,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset .sp 16) from rfl]
  change s.mem.canRead (s.sp+16#64) 8 = true at access
  evaluateScalar inst208
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst212 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.sp+24),pc := s.pc+4}

theorem at_inst212 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 212) :
    Path engine os.profile a.b [observe a.b.entry 53 s] s (inst212 s) := by
  apply wrapperAt e.geometry (size os _) ⟨53,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨53,by decide⟩ = .addSubImm .W64 .ADD (.gpr 9) .sp 24 false from rfl]
  evaluateScalar inst212
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst256 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (s.sp+16)),pc := s.pc+4}

theorem at_inst256 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 256)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 64 s] s (inst256 s) := by
  apply wrapperAt e.geometry (size os _) ⟨64,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨64,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset .sp 16) from rfl]
  change s.mem.canRead (s.sp+16#64) 8 = true at access
  evaluateScalar inst256
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst260 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.sp+24),pc := s.pc+4}

theorem at_inst260 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 260) :
    Path engine os.profile a.b [observe a.b.entry 65 s] s (inst260 s) := by
  apply wrapperAt e.geometry (size os _) ⟨65,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨65,by decide⟩ = .addSubImm .W64 .ADD (.gpr 9) .sp 24 false from rfl]
  evaluateScalar inst260
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst304 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (s.sp+16)),pc := s.pc+4}

theorem at_inst304 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 304)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 76 s] s (inst304 s) := by
  apply wrapperAt e.geometry (size os _) ⟨76,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨76,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset .sp 16) from rfl]
  change s.mem.canRead (s.sp+16#64) 8 = true at access
  evaluateScalar inst304
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst308 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.sp+24),pc := s.pc+4}

theorem at_inst308 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 308) :
    Path engine os.profile a.b [observe a.b.entry 77 s] s (inst308 s) := by
  apply wrapperAt e.geometry (size os _) ⟨77,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨77,by decide⟩ = .addSubImm .W64 .ADD (.gpr 9) .sp 24 false from rfl]
  evaluateScalar inst308
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst472 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (s.sp+16)),pc := s.pc+4}

theorem at_inst472 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 472)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 118 s] s (inst472 s) := by
  apply wrapperAt e.geometry (size os _) ⟨118,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨118,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset .sp 16) from rfl]
  change s.mem.canRead (s.sp+16#64) 8 = true at access
  evaluateScalar inst472
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst476 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.sp+24),pc := s.pc+4}

theorem at_inst476 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 476) :
    Path engine os.profile a.b [observe a.b.entry 119 s] s (inst476 s) := by
  apply wrapperAt e.geometry (size os _) ⟨119,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨119,by decide⟩ = .addSubImm .W64 .ADD (.gpr 9) .sp 24 false from rfl]
  evaluateScalar inst476
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst520 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (s.sp+16)),pc := s.pc+4}

theorem at_inst520 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 520)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 130 s] s (inst520 s) := by
  apply wrapperAt e.geometry (size os _) ⟨130,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨130,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset .sp 16) from rfl]
  change s.mem.canRead (s.sp+16#64) 8 = true at access
  evaluateScalar inst520
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst524 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.sp+24),pc := s.pc+4}

theorem at_inst524 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 524) :
    Path engine os.profile a.b [observe a.b.entry 131 s] s (inst524 s) := by
  apply wrapperAt e.geometry (size os _) ⟨131,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨131,by decide⟩ = .addSubImm .W64 .ADD (.gpr 9) .sp 24 false from rfl]
  evaluateScalar inst524
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst696 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (s.sp+16)),pc := s.pc+4}

theorem at_inst696 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 696)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 174 s] s (inst696 s) := by
  apply wrapperAt e.geometry (size os _) ⟨174,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨174,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset .sp 16) from rfl]
  change s.mem.canRead (s.sp+16#64) 8 = true at access
  evaluateScalar inst696
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst700 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.sp+24),pc := s.pc+4}

theorem at_inst700 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 700) :
    Path engine os.profile a.b [observe a.b.entry 175 s] s (inst700 s) := by
  apply wrapperAt e.geometry (size os _) ⟨175,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨175,by decide⟩ = .addSubImm .W64 .ADD (.gpr 9) .sp 24 false from rfl]
  evaluateScalar inst700
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst744 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (s.mem.read64 (s.sp+16)),pc := s.pc+4}

theorem at_inst744 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 744)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 186 s] s (inst744 s) := by
  apply wrapperAt e.geometry (size os _) ⟨186,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨186,by decide⟩ = .ldr .W64 .X64 false (.gpr 10) (.Offset .sp 16) from rfl]
  change s.mem.canRead (s.sp+16#64) 8 = true at access
  evaluateScalar inst744
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

def inst748 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.sp+24),pc := s.pc+4}

theorem at_inst748 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 748) :
    Path engine os.profile a.b [observe a.b.entry 187 s] s (inst748 s) := by
  apply wrapperAt e.geometry (size os _) ⟨187,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨187,by decide⟩ = .addSubImm .W64 .ADD (.gpr 9) .sp 24 false from rfl]
  evaluateScalar inst748
  all_goals try rfl
  all_goals rw [BitVec.add_comm]

end Quic.StreamOut.ARM64
