import Proofs.QuicCvPutARM64Walk

namespace Quic.CvPut.ARM64
open Arm64 Quic.Baseline

set_option linter.unusedSimpArgs false

theorem permUnchanged (m : Memory) (p : Address) (b : Byte) (q : Address) :
    (m.write8 p b).perm q = m.perm q := by
  by_cases h : q = p
  · subst q
    cases h : m.cells p with
    | none => simp [Memory.write8, Memory.perm, Memory.rawPerm, h]
    | some v =>
      obtain ⟨perm, byte⟩ := v
      cases perm <;> simp [Memory.write8, Memory.perm, Memory.rawPerm, Perm.rwx, h]
  · simp [Memory.write8, Memory.perm, h]

theorem allPermUnchanged {m m' : Memory} (h : m'.perm = m.perm)
    (p : Address) (test : Option Perm → Bool) (n : Nat) :
    m'.allPerm test p n = m.allPerm test p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [Memory.allPerm, h, ih]

private theorem writeNoLazy (m : Memory) (p : Address) (f : BitVec 8) (q : Address)
    (n : Nat) (safe : m.allNoLazyFree q n = true) : (m.write8 p f).allNoLazyFree q n = true := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.allNoLazyFree, Bool.and_eq_true] at safe ⊢
    refine ⟨?_, ih _ safe.2⟩
    by_cases h : q = p
    · subst q
      cases hp : m.rawPerm p <;> simp [Memory.write8, Memory.isLazyFree, hp]
    · simpa [Memory.write8, Memory.isLazyFree, h] using safe.1

theorem readPermPreserved (m : Memory) (p : Address) (b : Byte) (q : Address) (n : Nat)
    (h : m.canRead q n = true) : (m.write8 p b).canRead q n = true := by
  simp only [Memory.canRead, Bool.and_eq_true] at h ⊢
  exact ⟨(allPermUnchanged (funext (permUnchanged m p b)) q _ n).trans h.1,
    writeNoLazy m p b q n h.2⟩

theorem writePermUnchanged {m m' : Memory} (h : m'.perm = m.perm) (p : Address) (n : Nat) :
    m'.canWrite p n = m.canWrite p n := allPermUnchanged h p _ n

theorem wordOther (m : Memory) (p q v : Word)
    (outside : ∀ i < 8, q ≠ atOffset p i) : (m.write64 p v).read8 q = m.read8 q := by
  have h₀ := outside 0 (by decide)
  have h₁ := outside 1 (by decide)
  have h₂ := outside 2 (by decide)
  have h₃ := outside 3 (by decide)
  have h₄ := outside 4 (by decide)
  have h₅ := outside 5 (by decide)
  have h₆ := outside 6 (by decide)
  have h₇ := outside 7 (by decide)
  simp [atOffset] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp [Memory.write64, Memory.write8, Memory.read8, h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇]

theorem wordPerm (m : Memory) (p v : Word) : (m.write64 p v).perm = m.perm := by
  funext a
  simp only [Memory.write64, permUnchanged]

theorem wordReadPerm (m : Memory) (p v q : Word) (n : Nat)
    (h : m.canRead q n = true) : (m.write64 p v).canRead q n = true := by
  simp only [Memory.write64, BitVec.add_zero]
  repeat apply readPermPreserved
  exact h

theorem wordWrites (m : Memory) (p v : Word) :
    Writes p (octets v 8) m.read8 (m.write64 p v).read8 := by
  constructor
  · intro i hi
    simp [octets] at hi
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [octets, Memory.write64, Memory.write8, Memory.read8, atOffset] <;> rfl
  · exact fun q h => wordOther m p q v h

theorem separatorWrites (m : Memory) (p : Word) :
    Writes p [121,0] m.read8 (m.write16 p 121).read8 := by
  constructor
  · intro i hi
    simp at hi
    have cases : i = 0 ∨ i = 1 := by omega
    rcases cases with rfl|rfl <;> simp [Memory.write16, Memory.write8, Memory.read8, atOffset]
  · intro q h
    have h0 : q ≠ p := by simpa [atOffset] using h 0 (by decide)
    have h1 : q ≠ p+1#64 := h 1 (by decide)
    simp [Memory.write16, Memory.write8, Memory.read8, h0, h1]

theorem wordCanWrite (m : Memory) (p v q : Word) (n : Nat) :
    (m.write64 p v).canWrite q n = m.canWrite q n :=
  writePermUnchanged (wordPerm m p v) q n

set_option maxRecDepth 15000
set_option maxHeartbeats 2200000

def putWords (m : Memory) (a : Word) (off : Nat) : List Word → Memory
  | [] => m
  | v :: vs => putWords (m.write64 (atOffset a off) v) a (off+8) vs

theorem wordCount (vs : List Word) : (vs.flatMap (octets · 8)).length = vs.length*8 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    simp [octets,Nat.add_mul,Nat.add_comm]

theorem putWritten (m : Memory) (a : Word) (off : Nat) (vs : List Word) (bound : vs.length ≤ 14) :
    Writes (atOffset a off) (vs.flatMap (octets · 8)) m.read8 (putWords m a off vs).read8 := by
  induction vs generalizing m off with
  | nil => exact Writes.empty
  | cons v vs ih =>
    have tail := ih (m.write64 (atOffset a off) v) (off+8) (by simp at bound; omega)
    rw [List.flatMap_cons,putWords]
    refine (wordWrites m (atOffset a off) v).cat tail ?_ ?_
    · rw [offset_add]; rfl
    · rw [wordCount]
      simp only [octets,List.length_map,List.length_range]
      simp at bound
      omega

def headWords := (fixedWords false).take 11
def tailWords (server : Bool) := (fixedWords server).drop 11
def firstMem (m : Memory) (out : Word) := putWords m out 8 headWords
def lastMem (m : Memory) (out : Word) (server : Bool) :=
  (putWords m out 96 (tailWords server)).write16 (atOffset out 120) 121

theorem prefixWritten (m : Memory) (out : Word) (server : Bool) :
    Writes (atOffset out 8) (header server) m.read8 (lastMem (firstMem m out) out server).read8 := by
  have f := putWritten m out 8 headWords (by decide)
  have g := putWritten (firstMem m out) out 96 (tailWords server) (by cases server <;> decide)
  have j := separatorWrites (putWords (firstMem m out) out 96 (tailWords server)) (atOffset out 120)
  have h := f.cat g (by rw [offset_add]; rfl) (by cases server <;> decide +kernel)
  have full := h.cat j (by rw [offset_add]; cases server <;> rfl) (by cases server <;> decide +kernel)
  cases server <;> exact full

theorem rolePreserved (m : Memory) (out role : Word)
    (apart : ∀ j < 8, ∀ i < 88, atOffset role j ≠ atOffset (atOffset out 8) i) :
    (firstMem m out).read64 role = m.read64 role := by
  have same (i : Nat) (hi : i < 8) : (firstMem m out).read8 (atOffset role i) = m.read8 (atOffset role i) :=
    (putWritten m out 8 headWords (by decide)).2 _ (apart i hi)
  have e0 : (firstMem m out).read8 role = m.read8 role := by simpa [atOffset] using same 0 (by decide)
  have e1 := same 1 (by decide)
  have e2 := same 2 (by decide)
  have e3 := same 3 (by decide)
  have e4 := same 4 (by decide)
  have e5 := same 5 (by decide)
  have e6 := same 6 (by decide)
  have e7 := same 7 (by decide)
  simp [atOffset] at e1 e2 e3 e4 e5 e6 e7
  simp only [Memory.read64, BitVec.add_zero, e0,e1,e2,e3,e4,e5,e6,e7,same 1 (by decide),
    same 2 (by decide),
    same 3 (by decide),
    same 4 (by decide),
    same 5 (by decide),
    same 6 (by decide),
    same 7 (by decide)]

theorem putPerm (m : Memory) (a : Word) (off : Nat) (vs : List Word) :
    (putWords m a off vs).perm = m.perm := by
  induction vs generalizing m off with
  | nil => rfl
  | cons v vs ih => rw [putWords,ih,wordPerm]

theorem putRead (m : Memory) (a : Word) (off : Nat) (vs : List Word) (q : Word) (n : Nat)
    (h : m.canRead q n = true) : (putWords m a off vs).canRead q n = true := by
  induction vs generalizing m off with
  | nil => exact h
  | cons v vs ih => exact ih _ _ (wordReadPerm _ _ _ _ _ h)

theorem lastPerm (m : Memory) (a : Word) (server : Bool) :
    (lastMem (firstMem m a) a server).perm = m.perm := by
  funext p
  simp only [lastMem,firstMem,Memory.write16,permUnchanged,putPerm]

theorem lastRead (m : Memory) (a : Word) (server : Bool) (q : Word) (n : Nat)
    (h : m.canRead q n = true) : (lastMem (firstMem m a) a server).canRead q n = true := by
  unfold lastMem firstMem Memory.write16
  exact readPermPreserved _ _ _ _ _ (readPermPreserved _ _ _ _ _
    (putRead _ _ _ _ _ _ (putRead _ _ _ _ _ _ h)))

end Quic.CvPut.ARM64
