import Proofs.QuicOnClientHelloARM64OctetCertify

namespace Quic.OnClientHello.ARM64.Octet

open Arm64
open Quic.Baseline Quic.OnClientHello.Registered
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

theorem prepDecode0 (k : ByteField) :
    instruction ⟨wordIndex k + 0,by cases k <;> decide⟩ = .str .X64 (.gpr 0) (.Offset .sp 24) := by cases k <;> rfl

theorem prepDecode1 (k : ByteField) :
    instruction ⟨wordIndex k + 1,by cases k <;> decide⟩ = .ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 0) 0) := by cases k <;> rfl

theorem prepDecode2 (k : ByteField) :
    instruction ⟨wordIndex k + 2,by cases k <;> decide⟩ = .str .B8 (.gpr 9) (.Offset .sp 0) := by cases k <;> rfl

theorem prepDecode3 (k : ByteField) :
    instruction ⟨wordIndex k + 3,by cases k <;> decide⟩ = .moveWide .W64 .MOVZ (.gpr 9) 1 0 := by cases k <;> rfl

theorem prepDecode4 (k : ByteField) :
    instruction ⟨wordIndex k + 4,by cases k <;> decide⟩ = .str .X64 (.gpr 9) (.Offset .sp 8) := by cases k <;> rfl

theorem prepDecode5 (k : ByteField) :
    instruction ⟨wordIndex k + 5,by cases k <;> decide⟩ = .addSubImm .W64 .ADD (.gpr 0) .sp 0 false := by cases k <;> rfl

theorem prepDecode6 (k : ByteField) :
    instruction ⟨wordIndex k + 6,by cases k <;> decide⟩ = .addSubImm .W64 .ADD (.gpr 1) .sp 8 false := by cases k <;> rfl

theorem prepDecode7 (k : ByteField) :
    instruction ⟨wordIndex k + 7,by cases k <;> decide⟩ = .addSubImm .W64 .ADD (.gpr 2) .sp 16 false := by cases k <;> rfl

def prep0 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+24) (reg s 0),pc := s.pc+4}

theorem at_prep0 (k : ByteField) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 0))
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+24) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry (wordIndex k + 0) s] s (prep0 s) := by
  have pos : wordOffset k + 0 = 4 * (wordIndex k + 0) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨wordIndex k + 0,by cases k <;> decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [prepDecode0 k]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64] at access
  evaluateScalar prep0
  all_goals try rfl

def prep4 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 ((s.mem.read8 (reg s 0)).setWidth 64),pc := s.pc+4}

theorem at_prep4 (k : ByteField) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 4))
    (access : s.mem.canRead (reg s 0) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry (wordIndex k + 1) s] s (prep4 s) := by
  have pos : wordOffset k + 4 = 4 * (wordIndex k + 1) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨wordIndex k + 1,by cases k <;> decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [prepDecode1 k]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64] at access
  evaluateScalar prep4
  all_goals try rfl

def prep8 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write8 s.sp ((reg s 9).setWidth 8),pc := s.pc+4}

theorem at_prep8 (k : ByteField) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 8))
    (al : s.spAligned = true) (access : s.mem.canWrite s.sp 1 = true) :
    Path engine os.profile a.b [observe a.b.entry (wordIndex k + 2) s] s (prep8 s) := by
  have pos : wordOffset k + 8 = 4 * (wordIndex k + 2) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨wordIndex k + 2,by cases k <;> decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [prepDecode2 k]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64] at access
  evaluateScalar prep8
  all_goals try rfl

def prep12 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 1,pc := s.pc+4}

theorem at_prep12 (k : ByteField) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 12)) :
    Path engine os.profile a.b [observe a.b.entry (wordIndex k + 3) s] s (prep12 s) := by
  have pos : wordOffset k + 12 = 4 * (wordIndex k + 3) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨wordIndex k + 3,by cases k <;> decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [prepDecode3 k]
  evaluateScalar prep12
  all_goals try rfl

def prep16 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+8) (reg s 9),pc := s.pc+4}

theorem at_prep16 (k : ByteField) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 16))
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+8) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry (wordIndex k + 4) s] s (prep16 s) := by
  have pos : wordOffset k + 16 = 4 * (wordIndex k + 4) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨wordIndex k + 4,by cases k <;> decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [prepDecode4 k]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64] at access
  evaluateScalar prep16
  all_goals try rfl

def prep20 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.sp),pc := s.pc+4}

theorem at_prep20 (k : ByteField) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 20)) :
    Path engine os.profile a.b [observe a.b.entry (wordIndex k + 5) s] s (prep20 s) := by
  have pos : wordOffset k + 20 = 4 * (wordIndex k + 5) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨wordIndex k + 5,by cases k <;> decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [prepDecode5 k]
  evaluateScalar prep20
  all_goals try rfl

def prep24 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.sp+8),pc := s.pc+4}

theorem at_prep24 (k : ByteField) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 24)) :
    Path engine os.profile a.b [observe a.b.entry (wordIndex k + 6) s] s (prep24 s) := by
  have pos : wordOffset k + 24 = 4 * (wordIndex k + 6) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨wordIndex k + 6,by cases k <;> decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [prepDecode6 k]
  evaluateScalar prep24
  rw [BitVec.add_comm]
  all_goals try rfl

def prep28 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (s.sp+16),pc := s.pc+4}

theorem at_prep28 (k : ByteField) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 28)) :
    Path engine os.profile a.b [observe a.b.entry (wordIndex k + 7) s] s (prep28 s) := by
  have pos : wordOffset k + 28 = 4 * (wordIndex k + 7) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨wordIndex k + 7,by cases k <;> decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [prepDecode7 k]
  evaluateScalar prep28
  rw [BitVec.add_comm]
  all_goals try rfl

end Quic.OnClientHello.ARM64.Octet
