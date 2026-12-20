import Proofs.QuicOnClientHelloARM64DecodeWord

namespace Quic.OnClientHello.ARM64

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

theorem reload44Decode (k : Field) :
    instruction ⟨wordIndex k + 11,by cases k <;> decide⟩ = .cbz .W64 true (.gpr 0) (match k with | .legacy => 1864 | .suites => 1692 | .suite => 1588 | .block => 1344 | .tag => 1236 | .length => 1152 | .version => 912 | .groups => 816 | .group => 716 | .shares => 608 | .shareGroup => 508 | .shareLength => 420) := by
  cases k <;> rfl

def reload44 (s : Arm64.State) : Arm64.State :=
  {s with pc := s.pc+4}

theorem at_reload44 (k : Field) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 44)) (status : reg s 0 = 0) :
    Path engine os.profile a.b [observe a.b.entry (wordIndex k + 11) s] s (reload44 s) := by
  have pos : wordOffset k + 44 = 4 * (wordIndex k + 11) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨wordIndex k + 11,by cases k <;> decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [reload44Decode k]
  change s.regs.read 0#5 = 0#64 at status
  evaluateScalar reload44
  all_goals try rfl

theorem reload48Decode (k : Field) :
    instruction ⟨wordIndex k + 12,by cases k <;> decide⟩ = .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 24) := by
  cases k <;> rfl

def reload48 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (s.mem.read64 (s.sp+24)),pc := s.pc+4}

theorem at_reload48 (k : Field) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 48))
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+24) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry (wordIndex k + 12) s] s (reload48 s) := by
  have pos : wordOffset k + 48 = 4 * (wordIndex k + 12) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨wordIndex k + 12,by cases k <;> decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [reload48Decode k]
  simp at access
  evaluateScalar reload48
  all_goals try rfl

theorem reload52Decode (k : Field) :
    instruction ⟨wordIndex k + 13,by cases k <;> decide⟩ = .addSubImm .W64 .ADD (.gpr 0) (.gpr 0) 2 false := by
  cases k <;> rfl

def reload52 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 0 + 2),pc := s.pc+4}

theorem at_reload52 (k : Field) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 52)) :
    Path engine os.profile a.b [observe a.b.entry (wordIndex k + 13) s] s (reload52 s) := by
  have pos : wordOffset k + 52 = 4 * (wordIndex k + 13) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨wordIndex k + 13,by cases k <;> decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [reload52Decode k]
  evaluateScalar reload52
  rw [BitVec.add_comm (2#64)]

theorem reload56Decode (k : Field) :
    instruction ⟨wordIndex k + 14,by cases k <;> decide⟩ = .ldr .W64 .X64 false (.gpr 1) (.Offset .sp 16) := by
  cases k <;> rfl

def reload56 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (s.mem.read64 (s.sp+16)),pc := s.pc+4}

theorem at_reload56 (k : Field) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (wordOffset k + 56))
    (al : s.spAligned = true) (access : s.mem.canRead (s.sp+16) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry (wordIndex k + 14) s] s (reload56 s) := by
  have pos : wordOffset k + 56 = 4 * (wordIndex k + 14) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨wordIndex k + 14,by cases k <;> decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [reload56Decode k]
  simp at access
  evaluateScalar reload56
  all_goals try rfl

end Quic.OnClientHello.ARM64
