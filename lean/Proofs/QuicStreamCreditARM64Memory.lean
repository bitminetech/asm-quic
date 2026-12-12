import Proofs.QuicStreamCreditARM64Steps

namespace Quic.StreamCredit.ARM64

open Arm64 Baseline

private theorem read8_write8_other (m : Memory) (p q : Word) (v : BitVec 8) (out : q ≠ p) :
    (m.write8 p v).read8 q = m.read8 q := by
  simp [Memory.read8, Memory.write8, out]

theorem read8_write64_other (m : Memory) (p q v : Word)
    (outside : ∀ k : Nat, k < 8 → q ≠ p + BitVec.ofNat 64 k) :
    (m.write64 p v).read8 q = m.read8 q := by
  unfold Memory.write64
  rw [read8_write8_other _ _ _ _ (outside 7 (by decide)),
    read8_write8_other _ _ _ _ (outside 6 (by decide)),
    read8_write8_other _ _ _ _ (outside 5 (by decide)),
    read8_write8_other _ _ _ _ (outside 4 (by decide)),
    read8_write8_other _ _ _ _ (outside 3 (by decide)),
    read8_write8_other _ _ _ _ (outside 2 (by decide)),
    read8_write8_other _ _ _ _ (outside 1 (by decide)),
    read8_write8_other _ _ _ _ (outside 0 (by decide))]


private theorem perm_write8 (m : Memory) (a q : Word) (v : BitVec 8) :
    (m.write8 a v).perm q = m.perm q := by
  by_cases eq : q = a
  · subst q
    unfold Memory.perm Memory.write8 Memory.rawPerm
    simp only [ite_true]
    cases h : m.cells a with
    | none => rfl
    | some cell =>
      rcases cell with ⟨p, byte⟩
      cases p <;> rfl
  · simp [Memory.perm, Memory.write8, eq]

private theorem allPerm_write8 (m : Memory) (p : Option Perm → Bool) (a q : Word)
    (v : BitVec 8) (n : Nat) : (m.write8 a v).allPerm p q n = m.allPerm p q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => simp [Memory.allPerm, perm_write8, ih]

@[simp] theorem writable_write64 (m : Memory) (a q v : Word) (n : Nat) :
    (m.write64 a v).canWrite q n = m.canWrite q n := by
  simp [Memory.canWrite, Memory.write64, allPerm_write8]

private theorem readable_write8 (m : Memory) (a q : Word) (v : BitVec 8) (n : Nat)
    (h : m.canRead q n = true) : (m.write8 a v).canRead q n = true := by
  simp only [Memory.canRead, Bool.and_eq_true, allPerm_write8] at h ⊢
  refine ⟨h.1, ?_⟩
  have noLazy := h.2
  clear h
  induction n generalizing q with
  | zero => simp [Memory.allNoLazyFree]
  | succ n ih =>
    simp only [Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at *
    refine ⟨?_, ih _ noLazy.2⟩
    by_cases eq : q = a
    · subst q
      cases raw : m.rawPerm a <;> simp [Memory.isLazyFree, Memory.write8, raw]
    · simpa [Memory.isLazyFree, Memory.write8, eq] using noLazy.1

theorem readable_write64 (m : Memory) (a q v : Word) (n : Nat)
    (h : m.canRead q n = true) : (m.write64 a v).canRead q n = true := by
  unfold Memory.write64
  repeat apply readable_write8
  exact h

def CodeApart (base addr : Word) (width : Nat) : Prop :=
  ∀ i, i < width → ∀ j, j < image.length →
    addr + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j

set_option maxRecDepth 2000 in
theorem image_write8 {base pointer : Word} {m : Memory}
    (loaded : HasImage base m) (apart : CodeApart base pointer 1) (byte : BitVec 8) :
    HasImage base (m.write8 pointer byte) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let fetchAddress := base + BitVec.ofNat 64 (4 * i.val)
  have distinct (j : Nat) (small : j < 4) : fetchAddress + BitVec.ofNat 64 j ≠ pointer := by
    unfold fetchAddress
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    symm
    have bound : i.val < 38 := i.isLt
    have away := apart 0 (by decide) (4 * i.val + j) (by change 4 * i.val + j < 152; omega)
    simpa using away
  have cell (j : Nat) (small : j < 4) :
      (m.write8 pointer byte).cells (fetchAddress + BitVec.ofNat 64 j) =
        m.cells (fetchAddress + BitVec.ofNat 64 j) := by
    simp [Memory.write8, distinct j small]
  have p0 : (m.write8 pointer byte).cells fetchAddress = m.cells fetchAddress := by simpa using cell 0 (by decide)
  have p1 := cell 1 (by decide)
  have p2 := cell 2 (by decide)
  have p3 := cell 3 (by decide)
  change fetchAddress.toNat % 4 = 0 ∧ (m.write8 pointer byte).canExec fetchAddress 4 = true ∧
    (m.write8 pointer byte).read32 fetchAddress = words[i.val]
  have sameWord : (m.write8 pointer byte).read32 fetchAddress = m.read32 fetchAddress := by
    simp only [Memory.read32, Memory.read8, BitVec.add_zero]
    rw [p0, p1, p2, p3]
  have sameExec : (m.write8 pointer byte).canExec fetchAddress 4 = m.canExec fetchAddress 4 := by
    simp [Memory.canExec, allPerm_write8]
  exact ⟨align, sameExec.trans executable, sameWord.trans word⟩


private theorem apartByte {base pointer : Word} {width : Nat}
    (apart : CodeApart base pointer width) (i : Nat) (hi : i < width) :
    CodeApart base (pointer + BitVec.ofNat 64 i) 1 := by
  intro k hk j hj
  have : k = 0 := by omega
  subst k
  simpa using apart i hi j hj

theorem image_write64 {base pointer : Word} {m : Memory}
    (loaded : HasImage base m) (apart : CodeApart base pointer 8) (value : Word) :
    HasImage base (m.write64 pointer value) := by
  simp only [Memory.write64]
  refine image_write8 ?_ (apartByte apart 7 (by decide)) _
  refine image_write8 ?_ (apartByte apart 6 (by decide)) _
  refine image_write8 ?_ (apartByte apart 5 (by decide)) _
  refine image_write8 ?_ (apartByte apart 4 (by decide)) _
  refine image_write8 ?_ (apartByte apart 3 (by decide)) _
  refine image_write8 ?_ (apartByte apart 2 (by decide)) _
  refine image_write8 ?_ (apartByte apart 1 (by decide)) _
  exact image_write8 loaded (apartByte apart 0 (by decide)) _


@[simp] theorem perm_write64 (m : Memory) (a q v : Word) :
    (m.write64 a v).perm q = m.perm q := by
  simp [Memory.write64, perm_write8]

theorem read64_write64_other (m : Memory) (p q v : Word)
    (apart : ∀ i < 8, ∀ j < 8, q + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    (m.write64 p v).read64 q = m.read64 q := by
  have keep (i : Nat) (hi : i < 8) :
      (m.write64 p v).read8 (q + BitVec.ofNat 64 i) = m.read8 (q + BitVec.ofNat 64 i) :=
    read8_write64_other _ _ _ _ (apart i hi)
  simp only [Memory.read64]
  rw [keep 0 (by decide), keep 1 (by decide), keep 2 (by decide), keep 3 (by decide), keep 4 (by decide), keep 5 (by decide), keep 6 (by decide), keep 7 (by decide)]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3000000 in
theorem read64_write64 (m : Memory) (p v : BitVec 64) : (m.write64 p v).read64 p = v := by
  simp only [Memory.read64, Memory.write64, Memory.read8, Memory.write8]
  simp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [BitVec.getElem_append, BitVec.getElem_extractLsb']
  all_goals repeat (rw [BitVec.getElem_append]; simp)
  all_goals simp [BitVec.getElem_extractLsb']

end Quic.StreamCredit.ARM64
