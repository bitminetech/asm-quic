import Proofs.QuicTPReadARM64CopyWindow
import Proofs.QuicTPReadArguments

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


def readIndex : ReadKind → Nat
  | .tag => 27
  | .size => 56
  | .integer => 110

def readOffset (k : ReadKind) := 4 * readIndex k

theorem readDecode0 (k : ReadKind) :
    instruction ⟨readIndex k + 0,by cases k <;> decide⟩ = .addSubShift .W64 .SUBS .xzr (.gpr 0) (.gpr 1) .LSL 0 := by
  cases k <;> rfl

def read0 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 0) (~~~reg s 1) true).2,pc := s.pc+4}

theorem readPath0 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 0)) :
    Path engine os.profile a.b [observe a.b.entry (readIndex k + 0) s] s (read0 s) := by
  have bound : readIndex k + 0 < words.length := by cases k <;> decide
  have pos : readOffset k + 0 = 4 * (readIndex k + 0) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨_,bound⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [readDecode0 k]
  evaluateScalar read0
  all_goals try rfl

theorem readDecode1 (k : ReadKind) :
    instruction ⟨readIndex k + 1,by cases k <;> decide⟩ = .bCond .CS 92 := by
  cases k <;> rfl

def read1 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CS s.pstate then {s with pc := s.pc+92} else {s with pc := s.pc+4}

theorem readPath1 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 4)) :
    Path engine os.profile a.b [observe a.b.entry (readIndex k + 1) s] s (read1 s) := by
  have bound : readIndex k + 1 < words.length := by cases k <;> decide
  have pos : readOffset k + 4 = 4 * (readIndex k + 1) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨_,bound⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [readDecode1 k]
  evaluateScalar read1
  all_goals try rfl

theorem readDecode2 (k : ReadKind) :
    instruction ⟨readIndex k + 2,by cases k <;> decide⟩ = .str .X64 (.gpr 0) (.Offset .sp 128) := by
  cases k <;> rfl

def read2 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+128) (reg s 0),pc := s.pc+4}

theorem readPath2 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 8))
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+128) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry (readIndex k + 2) s] s (read2 s) := by
  have bound : readIndex k + 2 < words.length := by cases k <;> decide
  have pos : readOffset k + 8 = 4 * (readIndex k + 2) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨_,bound⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [readDecode2 k]
  simp at access
  evaluateScalar read2
  all_goals try rfl

theorem readDecode3 (k : ReadKind) :
    instruction ⟨readIndex k + 3,by cases k <;> decide⟩ = .addSubShift .W64 .SUB (.gpr 3) (.gpr 1) (.gpr 0) .LSL 0 := by
  cases k <;> rfl

def read3 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 3 (reg s 1 - reg s 0),pc := s.pc+4}

theorem readPath3 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 12)) :
    Path engine os.profile a.b [observe a.b.entry (readIndex k + 3) s] s (read3 s) := by
  have bound : readIndex k + 3 < words.length := by cases k <;> decide
  have pos : readOffset k + 12 = 4 * (readIndex k + 3) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨_,bound⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [readDecode3 k]
  evaluateScalar read3
  rw [BitVec.neg_eq_not_add,← BitVec.add_assoc,BitVec.add_comm 1#64,BitVec.add_comm]

theorem readDecode4 (k : ReadKind) :
    instruction ⟨readIndex k + 4,by cases k <;> decide⟩ = .addSubImm .W64 .SUBS .xzr (.gpr 3) 8 false := by
  cases k <;> rfl

def read4 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 3) (~~~8#64) true).2,pc := s.pc+4}

theorem readPath4 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 16)) :
    Path engine os.profile a.b [observe a.b.entry (readIndex k + 4) s] s (read4 s) := by
  have bound : readIndex k + 4 < words.length := by cases k <;> decide
  have pos : readOffset k + 16 = 4 * (readIndex k + 4) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨_,bound⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [readDecode4 k]
  evaluateScalar read4
  all_goals try rfl

theorem readDecode5 (k : ReadKind) :
    instruction ⟨readIndex k + 5,by cases k <;> decide⟩ = .moveWide .W64 .MOVZ (.gpr 4) 8 0 := by
  cases k <;> rfl

def read5 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 4 8,pc := s.pc+4}

theorem readPath5 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 20)) :
    Path engine os.profile a.b [observe a.b.entry (readIndex k + 5) s] s (read5 s) := by
  have bound : readIndex k + 5 < words.length := by cases k <;> decide
  have pos : readOffset k + 20 = 4 * (readIndex k + 5) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨_,bound⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [readDecode5 k]
  evaluateScalar read5
  all_goals try rfl

theorem readDecode6 (k : ReadKind) :
    instruction ⟨readIndex k + 6,by cases k <;> decide⟩ = .condSelect .W64 .CSEL (.gpr 3) (.gpr 3) (.gpr 4) .LS := by
  cases k <;> rfl

def read6 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 3 (if ConditionHolds .LS s.pstate then reg s 3 else reg s 4),pc := s.pc+4}

theorem readPath6 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 24)) :
    Path engine os.profile a.b [observe a.b.entry (readIndex k + 6) s] s (read6 s) := by
  have bound : readIndex k + 6 < words.length := by cases k <;> decide
  have pos : readOffset k + 24 = 4 * (readIndex k + 6) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨_,bound⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [readDecode6 k]
  evaluateScalar read6
  all_goals try rfl

theorem readDecode7 (k : ReadKind) :
    instruction ⟨readIndex k + 7,by cases k <;> decide⟩ = .str .X64 (.gpr 3) (.Offset .sp 104) := by
  cases k <;> rfl

def read7 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write64 (s.sp+104) (reg s 3),pc := s.pc+4}

theorem readPath7 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 28))
    (al : s.spAligned = true) (access : s.mem.canWrite (s.sp+104) 8 = true) :
    Path engine os.profile a.b [observe a.b.entry (readIndex k + 7) s] s (read7 s) := by
  have bound : readIndex k + 7 < words.length := by cases k <;> decide
  have pos : readOffset k + 28 = 4 * (readIndex k + 7) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨_,bound⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [readDecode7 k]
  simp at access
  evaluateScalar read7
  all_goals try rfl

theorem readDecode8 (k : ReadKind) :
    instruction ⟨readIndex k + 8,by cases k <;> decide⟩ = .addSubImm .W64 .ADD (.gpr 4) .sp 96 false := by
  cases k <;> rfl

def read8 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 4 (s.sp+96),pc := s.pc+4}

theorem readPath8 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 32)) :
    Path engine os.profile a.b [observe a.b.entry (readIndex k + 8) s] s (read8 s) := by
  have bound : readIndex k + 8 < words.length := by cases k <;> decide
  have pos : readOffset k + 32 = 4 * (readIndex k + 8) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨_,bound⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [readDecode8 k]
  evaluateScalar read8
  rw [BitVec.add_comm]

theorem readDecode9 (k : ReadKind) :
    instruction ⟨readIndex k + 9,by cases k <;> decide⟩ = .moveWide .W64 .MOVZ (.gpr 5) 0 0 := by
  cases k <;> rfl

def read9 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 5 0,pc := s.pc+4}

theorem readPath9 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 36)) :
    Path engine os.profile a.b [observe a.b.entry (readIndex k + 9) s] s (read9 s) := by
  have bound : readIndex k + 9 < words.length := by cases k <;> decide
  have pos : readOffset k + 36 = 4 * (readIndex k + 9) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨_,bound⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [readDecode9 k]
  evaluateScalar read9
  all_goals try rfl

theorem readDecode10 (k : ReadKind) :
    instruction ⟨readIndex k + 15,by cases k <;> decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 4) .LSL 0 := by
  cases k <;> rfl

def read10 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 4),pc := s.pc+4}

theorem readPath10 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 60)) :
    Path engine os.profile a.b [observe a.b.entry (readIndex k + 15) s] s (read10 s) := by
  have bound : readIndex k + 15 < words.length := by cases k <;> decide
  have pos : readOffset k + 60 = 4 * (readIndex k + 15) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨_,bound⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [readDecode10 k]
  evaluateScalar read10
  all_goals try rfl

theorem readDecode11 (k : ReadKind) :
    instruction ⟨readIndex k + 16,by cases k <;> decide⟩ = .addSubImm .W64 .ADD (.gpr 1) (.gpr 4) 8 false := by
  cases k <;> rfl

def read11 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 4+8),pc := s.pc+4}

theorem readPath11 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 64)) :
    Path engine os.profile a.b [observe a.b.entry (readIndex k + 16) s] s (read11 s) := by
  have bound : readIndex k + 16 < words.length := by cases k <;> decide
  have pos : readOffset k + 64 = 4 * (readIndex k + 16) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨_,bound⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [readDecode11 k]
  evaluateScalar read11
  rw [BitVec.add_comm]

theorem readDecode12 (k : ReadKind) :
    instruction ⟨readIndex k + 17,by cases k <;> decide⟩ = .addSubImm .W64 .ADD (.gpr 2) (.gpr 4) 16 false := by
  cases k <;> rfl

def read12 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 2 (reg s 4+16),pc := s.pc+4}

theorem readPath12 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 68)) :
    Path engine os.profile a.b [observe a.b.entry (readIndex k + 17) s] s (read12 s) := by
  have bound : readIndex k + 17 < words.length := by cases k <;> decide
  have pos : readOffset k + 68 = 4 * (readIndex k + 17) := by cases k <;> rfl
  rw [pos] at pc
  apply wrapperAt e.geometry (size os _) ⟨_,bound⟩
    (Framed.text e f).wrapper live pc _ (.nil _)
  rw [readDecode12 k]
  evaluateScalar read12
  rw [BitVec.add_comm]

end Quic.TPRead.ARM64
