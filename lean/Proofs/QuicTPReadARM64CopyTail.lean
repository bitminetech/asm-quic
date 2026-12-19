import Proofs.QuicTPReadARM64CopyFrame

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

variable {q : Pending}

set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execLogicalImm,execBitfield,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,extendVal,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, *]))

def publishOp0 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 11 (reg s 19+2040),pc := s.pc+4}

theorem publishOpStep0 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1108) :
    Path engine os.profile a.b [observe a.b.entry 277 s] s (publishOp0 s) := by
  apply wrapperAt e.geometry (size os _) ⟨277,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨277,by decide⟩ = .addSubImm .W64 .ADD (.gpr 11) (.gpr 19) 2040 false from rfl]
  evaluateScalar publishOp0
  rw [BitVec.add_comm]
  all_goals try rfl

def publishOp1 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 9 (s.mem.read64 (s.sp+160))).write 10 (s.mem.read64 (s.sp+160+8)),pc := s.pc+4}

theorem publishOpStep1 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1112)
    (al : s.spAligned = true) (lo : s.mem.canRead (s.sp+160) 8 = true)
    (hi : s.mem.canRead (s.sp+160+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 278 s] s (publishOp1 s) := by
  apply wrapperAt e.geometry (size os _) ⟨278,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨278,by decide⟩ = .ldp .W64 false (.gpr 9) (.gpr 10) (.Offset .sp 160) from rfl]
  try simp at lo
  try simp at hi
  evaluateScalar publishOp1
  all_goals try rfl

def publishOp2 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (reg s 11+0) (reg s 9)).write64 (reg s 11+0+8) (reg s 10),pc := s.pc+4}

theorem publishOpStep2 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1116)
    (lo : s.mem.canWrite (reg s 11+0) 8 = true) (hi : s.mem.canWrite (reg s 11+0+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 279 s] s (publishOp2 s) := by
  apply wrapperAt e.geometry (size os _) ⟨279,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨279,by decide⟩ = .stp .W64 (.gpr 9) (.gpr 10) (.Offset (.gpr 11) 0) from rfl]
  change s.mem.canWrite (s.regs.read 11#5+0) 8 = true at lo
  change s.mem.canWrite (s.regs.read 11#5+0+8) 8 = true at hi
  try simp at lo hi
  evaluateScalar publishOp2
  all_goals try rfl

def publishOp3 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 9 (s.mem.read64 (s.sp+176))).write 10 (s.mem.read64 (s.sp+176+8)),pc := s.pc+4}

theorem publishOpStep3 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1120)
    (al : s.spAligned = true) (lo : s.mem.canRead (s.sp+176) 8 = true)
    (hi : s.mem.canRead (s.sp+176+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 280 s] s (publishOp3 s) := by
  apply wrapperAt e.geometry (size os _) ⟨280,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨280,by decide⟩ = .ldp .W64 false (.gpr 9) (.gpr 10) (.Offset .sp 176) from rfl]
  try simp at lo
  try simp at hi
  evaluateScalar publishOp3
  all_goals try rfl

def publishOp4 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (reg s 11+16) (reg s 9)).write64 (reg s 11+16+8) (reg s 10),pc := s.pc+4}

theorem publishOpStep4 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1124)
    (lo : s.mem.canWrite (reg s 11+16) 8 = true) (hi : s.mem.canWrite (reg s 11+16+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 281 s] s (publishOp4 s) := by
  apply wrapperAt e.geometry (size os _) ⟨281,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨281,by decide⟩ = .stp .W64 (.gpr 9) (.gpr 10) (.Offset (.gpr 11) 16) from rfl]
  change s.mem.canWrite (s.regs.read 11#5+16) 8 = true at lo
  change s.mem.canWrite (s.regs.read 11#5+16+8) 8 = true at hi
  try simp at lo hi
  evaluateScalar publishOp4
  all_goals try rfl

def publishOp5 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 9 (s.mem.read64 (s.sp+192))).write 10 (s.mem.read64 (s.sp+192+8)),pc := s.pc+4}

theorem publishOpStep5 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1128)
    (al : s.spAligned = true) (lo : s.mem.canRead (s.sp+192) 8 = true)
    (hi : s.mem.canRead (s.sp+192+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 282 s] s (publishOp5 s) := by
  apply wrapperAt e.geometry (size os _) ⟨282,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨282,by decide⟩ = .ldp .W64 false (.gpr 9) (.gpr 10) (.Offset .sp 192) from rfl]
  try simp at lo
  try simp at hi
  evaluateScalar publishOp5
  all_goals try rfl

def publishOp6 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (reg s 11+32) (reg s 9)).write64 (reg s 11+32+8) (reg s 10),pc := s.pc+4}

theorem publishOpStep6 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1132)
    (lo : s.mem.canWrite (reg s 11+32) 8 = true) (hi : s.mem.canWrite (reg s 11+32+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 283 s] s (publishOp6 s) := by
  apply wrapperAt e.geometry (size os _) ⟨283,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨283,by decide⟩ = .stp .W64 (.gpr 9) (.gpr 10) (.Offset (.gpr 11) 32) from rfl]
  change s.mem.canWrite (s.regs.read 11#5+32) 8 = true at lo
  change s.mem.canWrite (s.regs.read 11#5+32+8) 8 = true at hi
  try simp at lo hi
  evaluateScalar publishOp6
  all_goals try rfl

def publishOp7 (s : Arm64.State) : Arm64.State :=
  {s with regs := (s.regs.write 9 (s.mem.read64 (s.sp+208))).write 10 (s.mem.read64 (s.sp+208+8)),pc := s.pc+4}

theorem publishOpStep7 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1136)
    (al : s.spAligned = true) (lo : s.mem.canRead (s.sp+208) 8 = true)
    (hi : s.mem.canRead (s.sp+208+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 284 s] s (publishOp7 s) := by
  apply wrapperAt e.geometry (size os _) ⟨284,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨284,by decide⟩ = .ldp .W64 false (.gpr 9) (.gpr 10) (.Offset .sp 208) from rfl]
  try simp at lo
  try simp at hi
  evaluateScalar publishOp7
  all_goals try rfl

def publishOp8 (s : Arm64.State) : Arm64.State :=
  {s with mem := (s.mem.write64 (reg s 11+48) (reg s 9)).write64 (reg s 11+48+8) (reg s 10),pc := s.pc+4}

theorem publishOpStep8 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1140)
    (lo : s.mem.canWrite (reg s 11+48) 8 = true) (hi : s.mem.canWrite (reg s 11+48+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 285 s] s (publishOp8 s) := by
  apply wrapperAt e.geometry (size os _) ⟨285,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨285,by decide⟩ = .stp .W64 (.gpr 9) (.gpr 10) (.Offset (.gpr 11) 48) from rfl]
  change s.mem.canWrite (s.regs.read 11#5+48) 8 = true at lo
  change s.mem.canWrite (s.regs.read 11#5+48+8) 8 = true at hi
  try simp at lo hi
  evaluateScalar publishOp8
  all_goals try rfl

def publishOp9 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (s.mem.read64 (s.sp+224)),pc := s.pc+4}

theorem publishOpStep9 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1144) (al : s.spAligned = true) (lo : s.mem.canRead (s.sp+224) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 286 s] s (publishOp9 s) := by
  apply wrapperAt e.geometry (size os _) ⟨286,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨286,by decide⟩ = .ldr .W64 .X64 false (.gpr 9) (.Offset .sp 224) from rfl]
  simp at lo
  evaluateScalar publishOp9
  all_goals try rfl

def publishOp10 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (reg s 19+2104) (reg s 9),pc := s.pc+4}

theorem publishOpStep10 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 1148) (lo : s.mem.canWrite (reg s 19+2104) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry 287 s] s (publishOp10 s) := by
  apply wrapperAt e.geometry (size os _) ⟨287,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨287,by decide⟩ = .str .X64 (.gpr 9) (.Offset (.gpr 19) 2104) from rfl]
  change s.mem.canWrite (s.regs.read 19#5+2104#64) 8 = true at lo
  evaluateScalar publishOp10
  all_goals try rfl

end Quic.TPRead.ARM64
