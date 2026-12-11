import Expected.QuicTPIntARM64Publish

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)

def publishSite (base : Word) (i : Nat) : Word := addr base (79+i)

def publishWidth (wide : Bool) : Nat := if wide then 8 else 1
def publishHead (wide : Bool) : Nat := if wide then 1 else 7

def publishChunkTrace (base : Word) (s : State) (wide : Bool) : List Observation :=
  if wide then
    [⟨publishSite base 1, [], []⟩, ⟨publishSite base 2, [], []⟩,
     ⟨publishSite base 3, [(ptr s 1, 8)], []⟩, ⟨publishSite base 4, [], [(ptr s 0, 8)]⟩,
     ⟨publishSite base 5, [], []⟩, ⟨publishSite base 6, [], []⟩]
  else
    [⟨publishSite base 7, [], []⟩, ⟨publishSite base 8, [(ptr s 1, 1)], []⟩,
     ⟨publishSite base 9, [], [(ptr s 0, 1)]⟩, ⟨publishSite base 10, [], []⟩,
     ⟨publishSite base 11, [], []⟩]

def publishChunkMemory (s : State) (wide : Bool) : Memory :=
  if wide then s.mem.write64 (ptr s 0) (s.mem.read64 (ptr s 1))
  else s.mem.write8 (ptr s 0) (s.mem.read8 (ptr s 1))

def PublishChunkExpected : Prop :=
  ∀ base s wide, s.pc = publishSite base (publishHead wide) → HasImage base s.mem →
    s.status = .Running → publishWidth wide ≤ (ptr s 2).toNat →
    s.mem.canRead (ptr s 1) (publishWidth wide) = true →
    s.mem.canWrite (ptr s 0) (publishWidth wide) = true →
    apart base 400 (ptr s 0) (publishWidth wide) →
    ∃ t, Fetched base s (publishChunkTrace base s wide) t ∧
      t.pc = publishSite base (publishHead wide) ∧ t.status = .Running ∧
      t.sp = s.sp ∧ t.mem = publishChunkMemory s wide ∧
      ptr t 0 = copyAt (ptr s 0) (publishWidth wide) ∧
      ptr t 1 = copyAt (ptr s 1) (publishWidth wide) ∧
      ptr t 2 = ptr s 2 - BitVec.ofNat 64 (publishWidth wide) ∧
      (∀ i : BitVec 5, 4 ≤ i.toNat → ptr t i = ptr s i)

def PublishTailGateExpected : Prop :=
  ∀ base s, s.pc = publishSite base 1 → HasImage base s.mem →
    s.status = .Running → (ptr s 2).toNat < 8 →
    ∃ t, Fetched base s [⟨publishSite base 1, [], []⟩, ⟨publishSite base 2, [], []⟩] t ∧
      t.pc = publishSite base 7 ∧ t.status = .Running ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
      (∀ i : BitVec 5, ptr t i = ptr s i)

def PublishEndExpected : Prop :=
  ∀ base s, s.pc = publishSite base 7 → HasImage base s.mem →
    s.status = .Running → ptr s 2 = 0 →
    ∃ t, Fetched base s [⟨publishSite base 7, [], []⟩, ⟨publishSite base 12, [], []⟩] t ∧
      t.pc = addr base 92 ∧ t.status = .Running ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
      ptr t 0 = 0 ∧ (∀ i : BitVec 5, i ≠ 0 → ptr t i = ptr s i)

structure PublishLoopEntry (base : Word) (s : State) (wide : Bool) (n : Nat) : Prop where
  pc : s.pc = publishSite base (publishHead wide)
  image : HasImage base s.mem
  live : s.status = .Running
  remaining : (ptr s 2).toNat = n
  bounded : n ≤ 24
  readable : ∀ i k, i + k ≤ n → s.mem.canRead (copyAt (ptr s 1) i) k = true
  writable : ∀ i k, i + k ≤ n → s.mem.canWrite (copyAt (ptr s 0) i) k = true
  codeSeparate : apart base 400 (ptr s 0) n

def publicationEvents (base src dst : Word) (wide : Bool) (n : Nat) : List Observation :=
  if publishWidth wide ≤ n then
    (if wide then
      [⟨publishSite base 1, [], []⟩, ⟨publishSite base 2, [], []⟩,
       ⟨publishSite base 3, [(src, 8)], []⟩, ⟨publishSite base 4, [], [(dst, 8)]⟩,
       ⟨publishSite base 5, [], []⟩, ⟨publishSite base 6, [], []⟩]
    else
      [⟨publishSite base 7, [], []⟩, ⟨publishSite base 8, [(src, 1)], []⟩,
       ⟨publishSite base 9, [], [(dst, 1)]⟩, ⟨publishSite base 10, [], []⟩,
       ⟨publishSite base 11, [], []⟩]) ++
      publicationEvents base (copyAt src (publishWidth wide)) (copyAt dst (publishWidth wide))
        wide (n - publishWidth wide)
  else if wide then
    [⟨publishSite base 1, [], []⟩, ⟨publishSite base 2, [], []⟩] ++
      publicationEvents base src dst false n
  else
    [⟨publishSite base 7, [], []⟩, ⟨publishSite base 12, [], []⟩]
termination_by 2*n + (if wide then 1 else 0)
decreasing_by all_goals cases wide <;> simp [publishWidth] at * <;> omega

def publicationMemory (src dst : Word) (wide : Bool) (n : Nat) (m : Memory) : Memory :=
  if publishWidth wide ≤ n then
    let chunk := if wide then m.write64 dst (m.read64 src) else m.write8 dst (m.read8 src)
    publicationMemory (copyAt src (publishWidth wide)) (copyAt dst (publishWidth wide))
      wide (n - publishWidth wide) chunk
  else if wide then publicationMemory src dst false n m
  else m
termination_by 2*n + (if wide then 1 else 0)
decreasing_by all_goals cases wide <;> simp [publishWidth] at * <;> omega

def PublishLoopExpected : Prop :=
  ∀ base s wide n, PublishLoopEntry base s wide n →
    ∃ t, Fetched base s (publicationEvents base (ptr s 1) (ptr s 0) wide n) t ∧
      t.pc = addr base 92 ∧ t.status = .Running ∧ t.sp = s.sp ∧ ptr t 0 = 0 ∧
      t.mem = publicationMemory (ptr s 1) (ptr s 0) wide n s.mem ∧
      (∀ i : BitVec 5, 4 ≤ i.toNat → ptr t i = ptr s i)

end Quic.TPInt.ARM64
