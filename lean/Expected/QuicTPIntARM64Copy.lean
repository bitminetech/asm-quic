import Expected.QuicTPIntARM64Writer

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)

def copyHead (stage : Fin 3) : Nat := writerSetup stage + 14

def copySource (s : State) : Word := s.sp + 56

def copyDestination (s : State) : Word := s.mem.read64 (s.sp + 64)

def copyWidth (s : State) : Word := s.mem.read64 (s.sp + 48)

structure CopySetupEntry (base : Word) (stage : Fin 3) (s : State) : Prop where
  image : HasImage base s.mem
  pc : s.pc = writerResume base stage
  live : s.status = .Running
  success : ptr s 0 = 0
  stackAligned : s.spAligned = true
  cursorReadable : s.mem.canRead (s.sp + 64) 8 = true
  widthReadable : s.mem.canRead (s.sp + 48) 8 = true

def copySetupTrace (base : Word) (stage : Fin 3) (s : State) : List Observation :=
  let ret := writerSetup stage + 8
  [⟨addr base ret, [], []⟩,
   ⟨addr base (ret + 2), [(s.sp + 64, 8)], []⟩,
   ⟨addr base (ret + 3), [], []⟩,
   ⟨addr base (ret + 4), [(s.sp + 48, 8)], []⟩,
   ⟨addr base (ret + 5), [], []⟩]

def CopySetupExpected : Prop :=
  ∀ base stage s, CopySetupEntry base stage s →
    ∃ t, Fetched base s (copySetupTrace base stage s) t ∧
      t.pc = addr base (copyHead stage) ∧ t.status = .Running ∧ t.mem = s.mem ∧
      t.sp = s.sp ∧ ptr t 0 = copyDestination s ∧ ptr t 1 = copySource s ∧
      ptr t 2 = copyWidth s ∧ ptr t 3 = copyDestination s + copyWidth s ∧
      (∀ i : BitVec 5, 4 ≤ i.toNat → ptr t i = ptr s i)

structure CopyIterationEntry (base : Word) (stage : Fin 3) (s : State) : Prop where
  image : HasImage base s.mem
  pc : s.pc = addr base (copyHead stage)
  live : s.status = .Running
  readable : s.mem.canRead (ptr s 1) 1 = true
  writable : s.mem.canWrite (ptr s 0) 1 = true
  codeSeparate : ∀ k, k < 400 → base + BitVec.ofNat 64 k ≠ ptr s 0

def copyIterationTrace (base : Word) (stage : Fin 3) (s : State) : List Observation :=
  let head := copyHead stage
  [⟨addr base head, [(ptr s 1, 1)], []⟩,
   ⟨addr base (head + 1), [], [(ptr s 0, 1)]⟩,
   ⟨addr base (head + 2), [], []⟩,
   ⟨addr base (head + 3), [], []⟩]

def CopyIterationExpected : Prop :=
  ∀ base stage s, CopyIterationEntry base stage s →
    ∃ t, Fetched base s (copyIterationTrace base stage s) t ∧
      t.pc = (if ptr s 0 + 1 = ptr s 3 then addr base (copyHead stage + 4)
        else addr base (copyHead stage)) ∧ t.status = .Running ∧ t.sp = s.sp ∧
      t.mem = s.mem.write8 (ptr s 0) (s.mem.read8 (ptr s 1)) ∧
      ptr t 0 = ptr s 0 + 1 ∧ ptr t 1 = ptr s 1 + 1 ∧
      (∀ i : BitVec 5, i ≠ 0 → i ≠ 1 → i ≠ 4 → ptr t i = ptr s i)

end Quic.TPInt.ARM64
