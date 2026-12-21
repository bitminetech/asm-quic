import Proofs.QuicFramesOutAckReply
import Proofs.QuicFramesOutARM64AckBack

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

def inst212 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (s.sp+24)),pc := s.pc+4}

theorem at_inst212 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 212)
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+24) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 53 s] s (inst212 s) := by
  apply wrapperAt e.geometry (size os _) ⟨53,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨53,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset .sp 24) from rfl]
  change s.mem.canRead (s.sp + 24#64) 8 = true at access
  evaluateScalar inst212
  all_goals try rfl

def inst216 (s : Arm64.State) : Arm64.State :=
  if reg s 9 = 0 then {s with pc := s.pc+348} else {s with pc := s.pc+4}

theorem at_inst216 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 216) :
    Path engine os.profile a.b [observe a.b.entry 54 s] s (inst216 s) := by
  apply wrapperAt e.geometry (size os _) ⟨54,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨54,by decide⟩ = .cbz .W64 false (.gpr 9) 348 from rfl]
  evaluateScalar inst216
  all_goals try rfl

def inst220 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 22 - 1184),pc := s.pc+4}

theorem at_inst220 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 220) :
    Path engine os.profile a.b [observe a.b.entry 55 s] s (inst220 s) := by
  apply wrapperAt e.geometry (size os _) ⟨55,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨55,by decide⟩ = .addSubImm .W64 .SUB (.gpr 21) (.gpr 22) 1184 false from rfl]
  evaluateScalar inst220
  rw [← BitVec.add_assoc,BitVec.add_comm (1#64 + _)]
  rfl
  all_goals try rfl

def inst224 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 21 (reg s 21 + reg s 9),pc := s.pc+4}

theorem at_inst224 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 224) :
    Path engine os.profile a.b [observe a.b.entry 56 s] s (inst224 s) := by
  apply wrapperAt e.geometry (size os _) ⟨56,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨56,by decide⟩ = .addSubShift .W64 .ADD (.gpr 21) (.gpr 21) (.gpr 9) .LSL 0 from rfl]
  evaluateScalar inst224
  try rw [BitVec.add_comm]
  all_goals try rfl

def inst228 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 26+40) 0,pc := s.pc+4}

theorem at_inst228 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 228)
    (access : s.mem.canWrite (reg s 26+40) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 57 s] s (inst228 s) := by
  apply wrapperAt e.geometry (size os _) ⟨57,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨57,by decide⟩ = .str .X64 .xzr (.Offset (.gpr 26) 40) from rfl]
  change s.mem.canWrite (s.regs.read 26#5+40#64) 8 = true at access
  evaluateScalar inst228
  all_goals try rfl

def inst232 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 18446744073709551615,pc := s.pc+4}

theorem at_inst232 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 232) :
    Path engine os.profile a.b [observe a.b.entry 58 s] s (inst232 s) := by
  apply wrapperAt e.geometry (size os _) ⟨58,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨58,by decide⟩ = .moveWide .W64 .MOVN (.gpr 9) 0 0 from rfl]
  evaluateScalar inst232
  all_goals try rfl

def inst236 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 26+48) (reg s 9),pc := s.pc+4}

theorem at_inst236 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 236)
    (access : s.mem.canWrite (reg s 26+48) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 59 s] s (inst236 s) := by
  apply wrapperAt e.geometry (size os _) ⟨59,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨59,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 26) 48) from rfl]
  change s.mem.canWrite (s.regs.read 26#5+48#64) 8 = true at access
  evaluateScalar inst236
  all_goals try rfl

def inst240 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (reg s 26)),pc := s.pc+4}

theorem at_inst240 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 240)
    (access : s.mem.canRead (reg s 26) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 60 s] s (inst240 s) := by
  apply wrapperAt e.geometry (size os _) ⟨60,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨60,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 26) 0) from rfl]
  change s.mem.canRead (s.regs.read 26#5) 8 = true at access
  evaluateScalar inst240
  all_goals try rfl

def inst244 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9 &&& 18446744073709551599),pc := s.pc+4}

theorem at_inst244 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 244) :
    Path engine os.profile a.b [observe a.b.entry 61 s] s (inst244 s) := by
  apply wrapperAt e.geometry (size os _) ⟨61,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨61,by decide⟩ = .logicalImm .W64 .AND (.gpr 9) (.gpr 9) 18446744073709551599 from rfl]
  evaluateScalar inst244
  all_goals try rfl

def inst248 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 26) (reg s 9),pc := s.pc+4}

theorem at_inst248 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 248)
    (access : s.mem.canWrite (reg s 26) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 62 s] s (inst248 s) := by
  apply wrapperAt e.geometry (size os _) ⟨62,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨62,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 26) 0) from rfl]
  change s.mem.canWrite (s.regs.read 26#5) 8 = true at access
  evaluateScalar inst248
  all_goals try rfl

def inst252 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+312}

theorem at_inst252 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 252) :
    Path engine os.profile a.b [observe a.b.entry 63 s] s (inst252 s) := by
  apply wrapperAt e.geometry (size os _) ⟨63,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨63,by decide⟩ = .b 312 from rfl]
  evaluateScalar inst252
  all_goals try rfl

end Quic.FramesOut.ARM64
