import Models.QuicTlsHashARM64
/-! Pair load/store lemmas adapted from asm-discv5 Discv5BucketARM64Execute. -/
namespace Quic.TlsHash.ARM64
open Arm64

def loadPair (s : State) (addr : BitVec 64) (a b : Reg) : State :=
  (s.writeReg64 a (s.mem.read64 addr)).writeReg64 b (s.mem.read64 (addr + 8))

theorem load_offset (base : BitVec 64) (s : State) (off : BitVec 64) (a b : Reg)
    (aligned : s.spAligned = true) (left : s.mem.canRead (s.sp + off) 8 = true)
    (right : s.mem.canRead (s.sp + off + 8) 8 = true) :
    (program base).evalInst (.ldp .W64 false a b (.Offset .sp off)) s =
      (loadPair s (s.sp + off) a b).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canRead (s.sp + off) 8 && s.mem.canRead (s.sp + off + 8) 8) then _ else _) = _
  rw [left, right]
  rfl

theorem load_last (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (left : s.mem.canRead s.sp 8 = true) (right : s.mem.canRead (s.sp + 8) 8 = true) :
    (program base).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) s =
      (loadPair (s.writeReg64 .sp (s.sp + 96)) s.sp (.gpr 29) .lr).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canRead s.sp 8 && s.mem.canRead (s.sp + 8) 8) then _ else _) = _
  rw [left, right]
  rfl

theorem restore_decode :
  decode words[10]! = some (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) ∧
  decode words[11]! = some (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) ∧
  decode words[12]! = some (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) ∧
  decode words[13]! = some (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) ∧
  decode words[14]! = some (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) ∧
  decode words[15]! = some (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) ∧
  decode words[16]! = some (.ret .lr) := by decide +kernel

theorem return_instruction (base : BitVec 64) (s : State) :
    (program base).evalInst (.ret .lr) s = s.setPC (s.readReg64 .lr) := by rfl

def savePair (s : State) (addr : BitVec 64) (a b : Reg) : State :=
  s.setMem ((s.mem.write64 addr (s.readReg64 a)).write64 (addr + 8) (s.readReg64 b))

theorem save_first (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (left : s.mem.canWrite (s.sp - 96#64) 8 = true)
    (right : s.mem.canWrite (s.sp - 96#64 + 8) 8 = true) :
    (program base).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) s =
      ((savePair s (s.sp - 96#64) (.gpr 29) .lr).writeReg64 .sp (s.sp - 96#64)).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canWrite (s.sp + (-96#64)) 8 && s.mem.canWrite (s.sp + (-96#64) + 8) 8) then _ else _) = _
  rw [← BitVec.sub_eq_add_neg, left, right]
  change ((savePair s (s.sp + (-96#64)) (.gpr 29) .lr).writeReg64 .sp (s.sp + (-96#64))).advancePC = _
  rw [← BitVec.sub_eq_add_neg]

theorem save_offset (base : BitVec 64) (s : State) (off : BitVec 64) (a b : Reg)
    (aligned : s.spAligned = true) (left : s.mem.canWrite (s.sp + off) 8 = true)
    (right : s.mem.canWrite (s.sp + off + 8) 8 = true) :
    (program base).evalInst (.stp .W64 a b (.Offset .sp off)) s =
      (savePair s (s.sp + off) a b).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canWrite (s.sp + off) 8 && s.mem.canWrite (s.sp + off + 8) 8) then _ else _) = _
  rw [left, right]
  rfl

theorem save_decode :
  decode words[0]! = some (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) ∧
  decode words[1]! = some (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) ∧
  decode words[2]! = some (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) ∧
  decode words[3]! = some (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) ∧
  decode words[4]! = some (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) ∧
  decode words[5]! = some (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) ∧
  decode words[6]! = some (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) := by decide +kernel

theorem restore27_keeps (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (left : s.mem.canRead (s.sp + 80) 8 = true)
    (right : s.mem.canRead (s.sp + 80 + 8) 8 = true) :
    let t := (program base).evalInst (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) s
    t.readReg64 .x0 = s.readReg64 .x0 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.readReg64 (.gpr 27) = s.mem.read64 (s.sp + 80) ∧
      t.readReg64 (.gpr 28) = s.mem.read64 (s.sp + 80 + 8) := by
  rw [load_offset base s 80 (.gpr 27) (.gpr 28) aligned left right]
  simp [loadPair, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]

def savedPair (a b : Reg) : Prop :=
  (a = .gpr 19 ∧ b = .gpr 20) ∨ (a = .gpr 21 ∧ b = .gpr 22) ∨
  (a = .gpr 23 ∧ b = .gpr 24) ∨ (a = .gpr 25 ∧ b = .gpr 26) ∨
  (a = .gpr 27 ∧ b = .gpr 28)

theorem saved_pair_keeps (base : BitVec 64) (s : State) (off : BitVec 64) (a b : Reg)
    (pair : savedPair a b) (aligned : s.spAligned = true)
    (left : s.mem.canRead (s.sp + off) 8 = true)
    (right : s.mem.canRead (s.sp + off + 8) 8 = true) :
    let t := (program base).evalInst (.ldp .W64 false a b (.Offset .sp off)) s
    t.readReg64 .x0 = s.readReg64 .x0 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
    t.readReg64 a = s.mem.read64 (s.sp + off) ∧
    t.readReg64 b = s.mem.read64 (s.sp + off + 8) := by
  rw [load_offset base s off a b aligned left right]
  rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [loadPair, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]

theorem last_pair_keeps (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (left : s.mem.canRead s.sp 8 = true) (right : s.mem.canRead (s.sp + 8) 8 = true) :
    let t := (program base).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) s
    t.readReg64 .x0 = s.readReg64 .x0 ∧ t.mem = s.mem ∧ t.sp = s.sp + 96 ∧
    t.readReg64 (.gpr 29) = s.mem.read64 s.sp ∧ t.readReg64 .lr = s.mem.read64 (s.sp + 8) := by
  rw [load_last base s aligned left right]
  simp [loadPair, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
end Quic.TlsHash.ARM64
