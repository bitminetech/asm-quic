import Proofs.QuicTPReadARM64GuardField
import Proofs.QuicTPReadStagedID

namespace Quic.TPRead.ARM64

open Arm64
open Quic.Baseline Quic.TPRead.Registered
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


def cidByteIndex : Identity → Nat
  | .original => 200
  | .initial => 230
  | .retry => 252

def cidByteOffset (k : Identity) := 4 * cidByteIndex k

theorem cidByteDecode0 (k : Identity) :
    instruction ⟨cidByteIndex k+0,by cases k <;> decide⟩ = .ldr .W32 .B8 false (.gpr 10) (.RegOffset (.gpr 21) (.gpr 9) .UXTX 0) := by
  cases k <;> rfl

theorem cidByteDecode1 (k : Identity) :
    instruction ⟨cidByteIndex k+1,by cases k <;> decide⟩ = .str .B8 (.gpr 10) (.RegOffset (.gpr 0) (.gpr 9) .UXTX 0) := by
  cases k <;> rfl

theorem cidByteDecode2 (k : Identity) :
    instruction ⟨cidByteIndex k+2,by cases k <;> decide⟩ = .addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false := by
  cases k <;> rfl

theorem cidByteDecode3 (k : Identity) :
    instruction ⟨cidByteIndex k+3,by cases k <;> decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 25) .LSL 0 := by
  cases k <;> rfl

theorem cidByteDecode4 (k : Identity) :
    instruction ⟨cidByteIndex k+4,by cases k <;> decide⟩ = .bCond .CC (-16) := by
  cases k <;> rfl

def cidByte0 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 10 ((s.mem.read8 (reg s 21+reg s 9)).setWidth 64),pc := s.pc+4}

theorem cidBytePath0 (k : Identity) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (cidByteOffset k + 0))
    (access : s.mem.canRead (reg s 21+reg s 9) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry (cidByteIndex k + 0) s] s (cidByte0 s) := by
  have bound : cidByteIndex k + 0 < words.length := by cases k <;> decide
  have pos : cidByteOffset k + 0 = 4 * (cidByteIndex k + 0) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨_,bound⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [cidByteDecode0 k]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64] at access
  evaluateScalar cidByte0
  all_goals try rfl

def cidByte1 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write8 (reg s 0+reg s 9) ((reg s 10).setWidth 8),pc := s.pc+4}

theorem cidBytePath1 (k : Identity) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (cidByteOffset k + 4))
    (access : s.mem.canWrite (reg s 0+reg s 9) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry (cidByteIndex k + 1) s] s (cidByte1 s) := by
  have bound : cidByteIndex k + 1 < words.length := by cases k <;> decide
  have pos : cidByteOffset k + 4 = 4 * (cidByteIndex k + 1) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨_,bound⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [cidByteDecode1 k]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64] at access
  evaluateScalar cidByte1
  all_goals try rfl

def cidByte2 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 9 (reg s 9+1),pc := s.pc+4}

theorem cidBytePath2 (k : Identity) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (cidByteOffset k + 8)) :
    Path engine os.profile a.b [observe a.b.entry (cidByteIndex k + 2) s] s (cidByte2 s) := by
  have bound : cidByteIndex k + 2 < words.length := by cases k <;> decide
  have pos : cidByteOffset k + 8 = 4 * (cidByteIndex k + 2) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨_,bound⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [cidByteDecode2 k]
  evaluateScalar cidByte2
  all_goals try rw [BitVec.add_comm]

def cidByte3 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 9) (~~~reg s 25) true).2,pc := s.pc+4}

theorem cidBytePath3 (k : Identity) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (cidByteOffset k + 12)) :
    Path engine os.profile a.b [observe a.b.entry (cidByteIndex k + 3) s] s (cidByte3 s) := by
  have bound : cidByteIndex k + 3 < words.length := by cases k <;> decide
  have pos : cidByteOffset k + 12 = 4 * (cidByteIndex k + 3) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨_,bound⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [cidByteDecode3 k]
  evaluateScalar cidByte3
  all_goals try rfl

def cidByte4 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+(-16)} else {s with pc := s.pc+4}

theorem cidBytePath4 (k : Identity) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (cidByteOffset k + 16)) :
    Path engine os.profile a.b [observe a.b.entry (cidByteIndex k + 4) s] s (cidByte4 s) := by
  have bound : cidByteIndex k + 4 < words.length := by cases k <;> decide
  have pos : cidByteOffset k + 16 = 4 * (cidByteIndex k + 4) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨_,bound⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [cidByteDecode4 k]
  evaluateScalar cidByte4
  all_goals try rfl

end Quic.TPRead.ARM64
