import Proofs.QuicFramesOutCryptoCommit
import Proofs.QuicFramesOutARM64ThroughMark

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

def inst908 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 9 (s.mem.read64 (s.sp+80))).write 12 (s.mem.read64 (s.sp+80+8)),pc := s.pc+4}

theorem at_inst908 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 908)
    (al : s.spAligned = true) (lo : s.mem.canRead (s.sp+80) 8 = true)
    (hi : s.mem.canRead (s.sp+80+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 227 s] s (inst908 s) := by
  apply wrapperAt e.geometry (size os _) ⟨227,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨227,by decide⟩ = .ldp .W64 false (.gpr 9) (.gpr 12) (.Offset .sp 80) from rfl]
  try simp at lo
  try simp at hi
  evaluateScalar inst908
  all_goals try rfl

def inst912 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 (reg s 9+reg s 12),pc := s.pc+4}

theorem at_inst912 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 912) :
    Path engine os.profile a.b [observe a.b.entry 228 s] s (inst912 s) := by
  apply wrapperAt e.geometry (size os _) ⟨228,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨228,by decide⟩ = .addSubShift .W64 .ADD (.gpr 10) (.gpr 9) (.gpr 12) .LSL 0 from rfl]
  evaluateScalar inst912
  rw [BitVec.add_comm]
  all_goals try rfl

def inst916 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 26+384) (reg s 10),pc := s.pc+4}

theorem at_inst916 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 916)
    (access : s.mem.canWrite (reg s 26+384) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 229 s] s (inst916 s) := by
  apply wrapperAt e.geometry (size os _) ⟨229,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨229,by decide⟩ = .str .X64 (.gpr 10) (.Offset (.gpr 26) 384) from rfl]
  change s.mem.canWrite (s.regs.read 26#5+384#64) 8 = true at access
  evaluateScalar inst916
  all_goals try rfl

def inst920 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 1,pc := s.pc+4}

theorem at_inst920 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 920) :
    Path engine os.profile a.b [observe a.b.entry 230 s] s (inst920 s) := by
  apply wrapperAt e.geometry (size os _) ⟨230,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨230,by decide⟩ = .moveWide .W64 .MOVZ (.gpr 0) 1 0 from rfl]
  evaluateScalar inst920
  all_goals try rfl

def inst924 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 4 (reg s 9 ||| (reg s 12 <<< 48)),pc := s.pc+4}

theorem at_inst924 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 924) :
    Path engine os.profile a.b [observe a.b.entry 231 s] s (inst924 s) := by
  apply wrapperAt e.geometry (size os _) ⟨231,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨231,by decide⟩ = .logicalShift .W64 .ORR (.gpr 4) (.gpr 9) (.gpr 12) .LSL 48 from rfl]
  evaluateScalar inst924
  all_goals try rfl

def inst928 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (s.sp+80) (reg s 0)).write64 (s.sp+88) (reg s 4),pc := s.pc+4}

theorem at_inst928 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 928)
    (al : s.spAligned = true) (lo : s.mem.canWrite (s.sp+80) 8 = true)
    (hi : s.mem.canWrite (s.sp+88) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 232 s] s (inst928 s) := by
  apply wrapperAt e.geometry (size os _) ⟨232,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨232,by decide⟩ = .stp .W64 (.gpr 0) (.gpr 4) (.Offset .sp 80) from rfl]
  have eq : s.sp+80+8 = s.sp+88 := by rw [BitVec.add_assoc];rfl
  change s.mem.canWrite (s.sp+80#64) 8 = true at lo
  change s.mem.canWrite (s.sp+88#64) 8 = true at hi
  change s.sp+80#64+8#64 = s.sp+88#64 at eq
  evaluateScalar inst928
  all_goals try rw [eq]
  all_goals try rfl

def inst932 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 23),pc := s.pc+4}

theorem at_inst932 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 932) :
    Path engine os.profile a.b [observe a.b.entry 233 s] s (inst932 s) := by
  apply wrapperAt e.geometry (size os _) ⟨233,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨233,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 23) .LSL 0 from rfl]
  evaluateScalar inst932
  all_goals try rfl

def inst936 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+80),pc := s.pc+4}

theorem at_inst936 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 936) :
    Path engine os.profile a.b [observe a.b.entry 234 s] s (inst936 s) := by
  apply wrapperAt e.geometry (size os _) ⟨234,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨234,by decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 80 false from rfl]
  evaluateScalar inst936
  rw [BitVec.add_comm]
  all_goals try rfl

def inst944 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 23+40),pc := s.pc+4}

theorem at_inst944 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 944) :
    Path engine os.profile a.b [observe a.b.entry 236 s] s (inst944 s) := by
  apply wrapperAt e.geometry (size os _) ⟨236,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨236,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) (.gpr 23) 40 false from rfl]
  evaluateScalar inst944
  rw [BitVec.add_comm]
  all_goals try rfl

def inst1128 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 23+40),pc := s.pc+4}

theorem at_inst1128 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1128) :
    Path engine os.profile a.b [observe a.b.entry 282 s] s (inst1128 s) := by
  apply wrapperAt e.geometry (size os _) ⟨282,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨282,by decide⟩ = .addSubImm .W64 .ADD (.gpr 0) (.gpr 23) 40 false from rfl]
  evaluateScalar inst1128
  rw [BitVec.add_comm]
  all_goals try rfl

end Quic.FramesOut.ARM64
