import Proofs.QuicCrxCompactARM64Fetch
import Proofs.QuicCrxCompactGeometry

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline

set_option maxRecDepth 8192

theorem preserveImage {base pointer : BitVec 64} {m : Memory}
    (loaded : Image base m)
    (apart : ∀ j, j < 288 → pointer ≠ base + BitVec.ofNat 64 j)
    (byte : BitVec 8) : Image base (m.write8 pointer byte) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let pc := site base i.val
  have distinct (j : Nat) (small : j < 4) : pc + BitVec.ofNat 64 j ≠ pointer := by
    unfold pc site offset
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    symm
    apply apart
    have bound : i.val < 72 := i.isLt
    omega
  have cell (j : Nat) (small : j < 4) :
      (m.write8 pointer byte).cells (pc + BitVec.ofNat 64 j) =
        m.cells (pc + BitVec.ofNat 64 j) := by
    simp [Memory.write8, distinct j small]
  have p0 : (m.write8 pointer byte).cells pc = m.cells pc := by simpa using cell 0 (by decide)
  have p1 := cell 1 (by decide)
  have p2 := cell 2 (by decide)
  have p3 := cell 3 (by decide)
  change pc.toNat % 4 = 0 ∧ (m.write8 pointer byte).canExec pc 4 = true ∧
    (m.write8 pointer byte).read32 pc = words[i.val]
  have sameExec : (m.write8 pointer byte).canExec pc 4 = m.canExec pc 4 := by
    simp only [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc]
    simp only [show 1#64 + 1#64 = 2#64 by decide, show 1#64 + 2#64 = 3#64 by decide]
    rw [p0, p1, p2, p3]
  have sameWord : (m.write8 pointer byte).read32 pc = m.read32 pc := by
    simp only [Memory.read32, Memory.read8, BitVec.add_zero]
    rw [p0, p1, p2, p3]
  exact ⟨align, sameExec.trans executable, sameWord.trans word⟩

theorem readWritten (m : Memory) (p : Address) (b : BitVec 8) : (m.write8 p b).read8 p = b := by
  simp [Memory.read8, Memory.write8]

theorem readUnchanged (m : Memory) (p q : Address) (b : BitVec 8) (h : q ≠ p) :
    (m.write8 p b).read8 q = m.read8 q := by simp [Memory.read8, Memory.write8, h]

theorem permUnchanged (m : Memory) (p : Address) (b : BitVec 8) (q : Address) :
    (m.write8 p b).perm q = m.perm q := by
  by_cases h : q = p
  · subst q
    cases h : m.cells p with
    | none => simp [Memory.write8, Memory.perm, Memory.rawPerm, h]
    | some v =>
      obtain ⟨perm, byte⟩ := v
      cases perm <;> simp [Memory.write8, Memory.perm, Memory.rawPerm, Perm.rwx, h]
  · simp [Memory.write8, Memory.perm, h]

theorem write64ByteView (m : Memory) (p v : Word) :
    (m.write64 p v).read8 = encodeWord m.read8 p v := by
  funext q
  unfold encodeWord
  by_cases bound : (q - p).toNat < 8
  · rw [if_pos bound]
    have address : q = offset p (q - p).toNat := by
      unfold offset
      rw [BitVec.ofNat_toNat]
      bv_omega
    have casesI : (q-p).toNat = 0 ∨ (q-p).toNat = 1 ∨ (q-p).toNat = 2 ∨
        (q-p).toNat = 3 ∨ (q-p).toNat = 4 ∨ (q-p).toNat = 5 ∨
        (q-p).toNat = 6 ∨ (q-p).toNat = 7 := by omega
    rcases casesI with eq | eq | eq | eq | eq | eq | eq | eq
    all_goals
      rw [eq] at address ⊢
      rw [address]
      simp only [Memory.write64, BitVec.add_zero, offset]
      first
      | rw [readWritten]
      | (
        repeat first
        | rw [readWritten]
        | rw [readUnchanged _ _ _ _ (by bv_omega)])
      rfl
  · rw [if_neg bound]
    have apart (i : Nat) (hi : i < 8) : q ≠ p + BitVec.ofNat 64 i := by
      intro eq
      subst q
      have sub : p + BitVec.ofNat 64 i - p = BitVec.ofNat 64 i := by bv_omega
      rw [sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega)] at bound
      exact bound hi
    simp only [Memory.write64, BitVec.add_zero]
    repeat first
    | rw [readUnchanged _ _ _ _ (apart _ (by decide))]
    | rw [readUnchanged _ _ _ _ (by simpa using apart 0 (by decide))]

theorem read64Written (m : Memory) (a v : Word) : (m.write64 a v).read64 a = v := by
  simp [Memory.write64, Memory.read64, Memory.write8, Memory.read8]
  simp only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 56 = 48 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 48 = 40 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 40 = 32 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 32 = 24 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8), BitVec.extractLsb'_eq_self]

theorem read8WordUnchanged (m : Memory) (p q v : Word)
    (outside : ∀ i < 8, q ≠ offset p i) : (m.write64 p v).read8 q = m.read8 q := by
  have h₀ := outside 0 (by decide)
  have h₁ := outside 1 (by decide)
  have h₂ := outside 2 (by decide)
  have h₃ := outside 3 (by decide)
  have h₄ := outside 4 (by decide)
  have h₅ := outside 5 (by decide)
  have h₆ := outside 6 (by decide)
  have h₇ := outside 7 (by decide)
  simp [offset] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp [Memory.write64, Memory.write8, Memory.read8, h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇]

theorem write64PermUnchanged (m : Memory) (p v : Word) :
    (m.write64 p v).perm = m.perm := by
  funext q
  simp only [Memory.write64, permUnchanged]

theorem write64Image {base pointer : Word} {m : Memory}
    (loaded : Image base m)
    (apart : ∀ i j, i < 8 → j < 288 → offset pointer i ≠ offset base j)
    (v : Word) : Image base (m.write64 pointer v) := by
  simp only [Memory.write64, BitVec.add_zero]
  refine preserveImage ?_ (fun j hj => by simpa [offset] using apart 7 j (by decide) hj) _
  refine preserveImage ?_ (fun j hj => by simpa [offset] using apart 6 j (by decide) hj) _
  refine preserveImage ?_ (fun j hj => by simpa [offset] using apart 5 j (by decide) hj) _
  refine preserveImage ?_ (fun j hj => by simpa [offset] using apart 4 j (by decide) hj) _
  refine preserveImage ?_ (fun j hj => by simpa [offset] using apart 3 j (by decide) hj) _
  refine preserveImage ?_ (fun j hj => by simpa [offset] using apart 2 j (by decide) hj) _
  refine preserveImage ?_ (fun j hj => by simpa [offset] using apart 1 j (by decide) hj) _
  refine preserveImage ?_ (fun j hj => by simpa [offset] using apart 0 j (by decide) hj) _
  exact loaded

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

theorem readPermPreserved (m : Memory) (p : Address) (b : BitVec 8) (q : Address) (n : Nat)
    (h : m.canRead q n = true) : (m.write8 p b).canRead q n = true := by
  simp only [Memory.canRead, Bool.and_eq_true] at h ⊢
  exact ⟨(allPermUnchanged (funext (permUnchanged m p b)) q _ n).trans h.1,
    writeNoLazy m p b q n h.2⟩

theorem read64Unchanged (m : Memory) (p q v : Word)
    (apart : ∀ i j, i < 8 → j < 8 → offset q i ≠ offset p j) :
    (m.write64 p v).read64 q = m.read64 q := by
  have eq (i : Nat) (hi : i < 8) :
      (m.write64 p v).read8 (offset q i) = m.read8 (offset q i) :=
    read8WordUnchanged m p (offset q i) v (fun j hj => apart i j hi hj)
  simp only [Memory.read64]
  simp only [offset] at eq
  rw [eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide),
    eq 4 (by decide), eq 5 (by decide), eq 6 (by decide), eq 7 (by decide)]

theorem wordReadPermPreserved (m : Memory) (p v q : Word) (n : Nat)
    (granted : m.canRead q n = true) : (m.write64 p v).canRead q n = true := by
  unfold Memory.write64
  repeat apply readPermPreserved
  exact granted

theorem writePermUnchanged {m m' : Memory} (h : m'.perm = m.perm) (p : Address) (n : Nat) :
    m'.canWrite p n = m.canWrite p n := allPermUnchanged h p _ n

theorem readSubset (m : Memory) (base : Word) (total i w : Nat)
    (extent : i + w ≤ total) (canRead : m.canRead base total = true) :
    m.canRead (offset base i) w = true := by
  have split (a : Word) (j k : Nat) :
      m.canRead a (j + k) = (m.canRead a j && m.canRead (offset a j) k) := by
    induction j generalizing a with
    | zero => simp [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree]
    | succ j ih =>
      rw [show j+1+k = (j+k)+1 by omega]
      have next (n : Nat) : m.canRead a (n+1) =
          (((m.perm a).r && !m.isLazyFree a) && m.canRead (a+1) n) := by
        simp [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Bool.and_assoc,
          Bool.and_left_comm, Bool.and_comm]
      rw [next, next, ih, show a+1 = offset a 1 from rfl, offsetAdd]
      simp [Nat.add_comm 1 j, Bool.and_assoc]
  rw [show total = i + (w + (total - (i+w))) by omega, split, split] at canRead
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp canRead).2).1

theorem writeSubset (m : Memory) (base : Word) (total i w : Nat)
    (extent : i + w ≤ total) (canWrite : m.canWrite base total = true) :
    m.canWrite (offset base i) w = true := by
  have split (a : Word) (j k : Nat) :
      m.canWrite a (j + k) = (m.canWrite a j && m.canWrite (offset a j) k) := by
    induction j generalizing a with
    | zero => simp [Memory.canWrite, Memory.allPerm]
    | succ j ih =>
      rw [show j+1+k = (j+k)+1 by omega]
      have next (n : Nat) : m.canWrite a (n+1) = (((m.perm a).w && !(m.perm a).x) && m.canWrite (a+1) n) := rfl
      rw [next, next, ih, show a+1 = offset a 1 from rfl, offsetAdd]
      simp [Nat.add_comm 1 j, Bool.and_assoc]
  rw [show total = i + (w + (total - (i+w))) by omega, split, split] at canWrite
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp canWrite).2).1

end Quic.CrxCompact.ARM64
