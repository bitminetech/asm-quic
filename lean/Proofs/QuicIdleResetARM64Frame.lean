import Models.QuicPTOPeriodUncappedARM64

namespace Quic.IdleReset.ARM64.Frame

open Arm64
open Quic.PTOPeriodUncapped (Word apart)
open Quic.PTOPeriodUncapped.ARM64 (addr)

set_option maxRecDepth 5000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

theorem word_roundtrip (m : Memory) (a x : Word) : (m.write64 a x).read64 a = x := by
  simp [Memory.write64, Memory.read64, Memory.write8, Memory.read8]
  simp only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 56 = 48 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 48 = 40 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 40 = 32 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 32 = 24 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8), BitVec.extractLsb'_eq_self]

private theorem write8_perm (m : Memory) (p a : Word) (b : BitVec 8) :
    (m.write8 p b).perm a = m.perm a := by
  by_cases eq : a = p
  · subst a
    simp only [Memory.perm, Memory.write8, Memory.rawPerm]
    cases m.cells p with
    | none => rfl
    | some cell =>
      obtain ⟨permission, byte⟩ := cell
      cases permission <;> rfl
  · simp [Memory.perm, Memory.rawPerm, Memory.write8, eq]

private theorem write64_perm (m : Memory) (p a x : Word) :
    (m.write64 p x).perm a = m.perm a := by
  simp only [Memory.write64, write8_perm]

private theorem write64_allPerm (m : Memory) (p a x : Word) (f : Option Perm → Bool) (n : Nat) :
    (m.write64 p x).allPerm f a n = m.allPerm f a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.allPerm, write64_perm]
    rw [ih]

theorem write64_canWrite (m : Memory) (p a x : Word) (n : Nat) :
    (m.write64 p x).canWrite a n = m.canWrite a n :=
  write64_allPerm m p a x _ n

private theorem write8_lazy (m : Memory) (p a : Word) (x : BitVec 8) :
    m.isLazyFree a = false → (m.write8 p x).isLazyFree a = false := by
  intro h
  by_cases eq : a = p
  · subst a
    simp only [Memory.isLazyFree, Memory.write8, if_true]
    cases m.rawPerm p <;> rfl
  · simpa only [Memory.isLazyFree, Memory.write8, eq, if_false] using h

private theorem write64_lazy (m : Memory) (p a x : Word) :
    m.isLazyFree a = false → (m.write64 p x).isLazyFree a = false := by
  intro h
  unfold Memory.write64
  repeat' apply write8_lazy
  exact h

private theorem write64_noLazy (m : Memory) (p a x : Word) (n : Nat) :
    m.allNoLazyFree a n = true → (m.write64 p x).allNoLazyFree a n = true := by
  induction n generalizing a with
  | zero => simp [Memory.allNoLazyFree]
  | succ n ih =>
    simp only [Memory.allNoLazyFree, Bool.and_eq_true]
    exact fun h => ⟨by have lazy := write64_lazy m p a x (by simpa using h.1); simp [lazy], ih _ h.2⟩

theorem write64_canRead (m : Memory) (p a x : Word) (n : Nat) :
    m.canRead a n = true → (m.write64 p x).canRead a n = true := by
  simp only [Memory.canRead, write64_allPerm, Bool.and_eq_true]
  exact fun h => ⟨h.1, write64_noLazy m p a x n h.2⟩

private theorem write64_outside (m : Memory) (p a x : Word)
    (outside : ∀ i < 8, a ≠ p + BitVec.ofNat 64 i) :
    (m.write64 p x).cells a = m.cells a := by
  have h0 : a ≠ p := by simpa using outside 0 (by decide)
  have h1 := outside 1 (by decide)
  have h2 := outside 2 (by decide)
  have h3 := outside 3 (by decide)
  have h4 := outside 4 (by decide)
  have h5 := outside 5 (by decide)
  have h6 := outside 6 (by decide)
  have h7 := outside 7 (by decide)
  simp [Memory.write64, Memory.write8, h0, h1, h2, h3, h4, h5, h6, h7]

theorem write64_readOutside (m : Memory) (p a x : Word) (h : apart a 8 p 8) :
    (m.write64 p x).read64 a = m.read64 a := by
  have cells (i : Nat) (hi : i < 8) :
      (m.write64 p x).cells (a + BitVec.ofNat 64 i) = m.cells (a + BitVec.ofNat 64 i) :=
    write64_outside m p _ x (h i hi)
  simp only [Memory.read64, Memory.read8, cells 0 (by decide), cells 1 (by decide),
    cells 2 (by decide), cells 3 (by decide), cells 4 (by decide), cells 5 (by decide),
    cells 6 (by decide), cells 7 (by decide)]

theorem subApart (h : apart a an b bn) (hi : i + m ≤ an) (hj : j + n ≤ bn) :
    apart (a + BitVec.ofNat 64 i) m (b + BitVec.ofNat 64 j) n := by
  intro k hk l hl
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega) _ (by omega)

theorem apartSymm (h : apart a an b bn) : apart b bn a an :=
  fun i hi j hj => (h j hj i hi).symm

theorem separateOffset (a : Word) (hi : i + m ≤ j) (hj : j + n ≤ 2^64) :
    apart (a + BitVec.ofNat 64 i) m (a + BitVec.ofNat 64 j) n := by
  intro k hk l hl
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  intro eq
  have eq' : BitVec.ofNat 64 (i + k) = BitVec.ofNat 64 (j + l) := by bv_omega
  have hx := congrArg BitVec.toNat eq'
  simp only [BitVec.toNat_ofNat] at hx
  omega

private theorem read32Stable (m n : Memory) (a : Word)
    (cells : ∀ j < 4, m.cells (a + BitVec.ofNat 64 j) = n.cells (a + BitVec.ofNat 64 j)) :
    m.read32 a = n.read32 a := by
  simp only [Memory.read32, Memory.read8, cells 0 (by decide), cells 1 (by decide), cells 2 (by decide), cells 3 (by decide)]

private theorem read32Apart (m : Memory) (p a x : Word) (h : apart a 4 p 8) :
    (m.write64 p x).read32 a = m.read32 a :=
  read32Stable _ _ _ (fun j hj => write64_outside _ _ _ _ (h j hj))

private theorem write64_canExec (m : Memory) (p a x : Word) (n : Nat) :
    (m.write64 p x).canExec a n = m.canExec a n :=
  write64_allPerm m p a x _ n

theorem stableImage {base p x : Word} {m : Memory} {ws : List (BitVec 32)}
    (image : ∀ i : Fin ws.length, let a := addr base i; a.toNat % 4 = 0 ∧
      m.canExec a 4 = true ∧ m.read32 a = ws[i.val])
    (h : apart base (4 * ws.length) p 8) :
    ∀ i : Fin ws.length, let a := addr base i; a.toNat % 4 = 0 ∧
      (m.write64 p x).canExec a 4 = true ∧ (m.write64 p x).read32 a = ws[i.val] := by
  intro i
  obtain ⟨ha, he, hw⟩ := image i
  refine ⟨ha, (write64_canExec m p _ x 4).trans he, ?_⟩
  rw [read32Apart _ _ _ _ (by
    simpa only [addr, BitVec.add_zero] using
      subApart h (i := 4 * i.val) (j := 0) (m := 4) (n := 8) (by have := i.isLt; omega) (by decide))]
  exact hw

theorem statePerm (w : List (Word × Word)) (m : Memory) (a : Word) (n : Nat) :
    (w.foldl (fun mem (addr, v) => mem.write64 addr v) m).canWrite a n = m.canWrite a n := by
  induction w generalizing m with
  | nil => rfl
  | cons head tail ih => rw [List.foldl_cons, ih, write64_canWrite]

theorem frameImage {base : Word} {ws : List (BitVec 32)} (m : Memory)
    (stores : List (Word × Word))
    (original : ∀ i : Fin ws.length, let a := addr base i; a.toNat % 4 = 0 ∧
      m.canExec a 4 = true ∧ m.read32 a = ws[i.val])
    (sep : ∀ store ∈ stores, apart base (4 * ws.length) store.1 8) :
    ∀ i : Fin ws.length, let a := addr base i
      let out := stores.foldl (fun mem (addr, value) => mem.write64 addr value) m
      a.toNat % 4 = 0 ∧ out.canExec a 4 = true ∧ out.read32 a = ws[i.val] := by
  induction stores generalizing m with
  | nil => exact original
  | cons head tail ih =>
    apply ih _ (stableImage original (sep head (by simp))) _
    intro w member
    exact sep w (by simp [member])

end Quic.IdleReset.ARM64.Frame
