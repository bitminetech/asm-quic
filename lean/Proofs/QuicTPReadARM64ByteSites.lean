import Proofs.QuicTPReadARM64Guard
import Proofs.QuicTPReadSiteKind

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


def byteIndex : ReadKind → Nat
  | .tag => 37
  | .size => 66
  | .integer => 120

def byteOffset (k : ReadKind) := 4 * byteIndex k

theorem byteDecode0 (k : ReadKind) :
    instruction ⟨byteIndex k+0,by cases k <;> decide⟩ = .ldr .W32 .B8 false (.gpr 6) (.RegOffset (.gpr 0) (.gpr 5) .UXTX 0) := by
  cases k <;> rfl

theorem byteDecode1 (k : ReadKind) :
    instruction ⟨byteIndex k+1,by cases k <;> decide⟩ = .str .B8 (.gpr 6) (.RegOffset (.gpr 4) (.gpr 5) .UXTX 0) := by
  cases k <;> rfl

theorem byteDecode2 (k : ReadKind) :
    instruction ⟨byteIndex k+2,by cases k <;> decide⟩ = .addSubImm .W64 .ADD (.gpr 5) (.gpr 5) 1 false := by
  cases k <;> rfl

theorem byteDecode3 (k : ReadKind) :
    instruction ⟨byteIndex k+3,by cases k <;> decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 3) .LSL 0 := by
  cases k <;> rfl

theorem byteDecode4 (k : ReadKind) :
    instruction ⟨byteIndex k+4,by cases k <;> decide⟩ = .bCond .CC (-16) := by
  cases k <;> rfl

def byte0 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 6 ((s.mem.read8 (reg s 0+reg s 5)).setWidth 64),pc := s.pc+4}

theorem bytePath0 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (byteOffset k + 0))
    (access : s.mem.canRead (reg s 0+reg s 5) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry (byteIndex k + 0) s] s (byte0 s) := by
  have bound : byteIndex k + 0 < words.length := by cases k <;> decide
  have pos : byteOffset k + 0 = 4 * (byteIndex k + 0) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨_,bound⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [byteDecode0 k]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64] at access
  evaluateScalar byte0
  all_goals try rfl

def byte1 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write8 (reg s 4+reg s 5) ((reg s 6).setWidth 8),pc := s.pc+4}

theorem bytePath1 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (byteOffset k + 4))
    (access : s.mem.canWrite (reg s 4+reg s 5) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry (byteIndex k + 1) s] s (byte1 s) := by
  have bound : byteIndex k + 1 < words.length := by cases k <;> decide
  have pos : byteOffset k + 4 = 4 * (byteIndex k + 1) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨_,bound⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [byteDecode1 k]
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64] at access
  evaluateScalar byte1
  all_goals try rfl

def byte2 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 5 (reg s 5+1),pc := s.pc+4}

theorem bytePath2 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (byteOffset k + 8)) :
    Path engine os.profile a.b [observe a.b.entry (byteIndex k + 2) s] s (byte2 s) := by
  have bound : byteIndex k + 2 < words.length := by cases k <;> decide
  have pos : byteOffset k + 8 = 4 * (byteIndex k + 2) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨_,bound⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [byteDecode2 k]
  evaluateScalar byte2
  all_goals try rw [BitVec.add_comm]

def byte3 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 5) (~~~reg s 3) true).2,pc := s.pc+4}

theorem bytePath3 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (byteOffset k + 12)) :
    Path engine os.profile a.b [observe a.b.entry (byteIndex k + 3) s] s (byte3 s) := by
  have bound : byteIndex k + 3 < words.length := by cases k <;> decide
  have pos : byteOffset k + 12 = 4 * (byteIndex k + 3) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨_,bound⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [byteDecode3 k]
  evaluateScalar byte3
  all_goals try rfl

def byte4 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+(-16)} else {s with pc := s.pc+4}

theorem bytePath4 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (byteOffset k + 16)) :
    Path engine os.profile a.b [observe a.b.entry (byteIndex k + 4) s] s (byte4 s) := by
  have bound : byteIndex k + 4 < words.length := by cases k <;> decide
  have pos : byteOffset k + 16 = 4 * (byteIndex k + 4) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨_,bound⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [byteDecode4 k]
  evaluateScalar byte4
  all_goals try rfl

end Quic.TPRead.ARM64
