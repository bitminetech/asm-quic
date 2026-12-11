import Proofs.QuicDetectLossARM64Prologue

namespace Quic.DetectLoss.ARM64

open Arm64
open Expected (Word)

set_option maxRecDepth 5000
set_option maxHeartbeats 450000

theorem word_roundtrip (m : Memory) (a x : Word) : (m.write64 a x).read64 a = x := by
  simp [Memory.write64, Memory.read64, Memory.write8, Memory.read8]
  simp only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 56 = 48 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 48 = 40 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 40 = 32 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 32 = 24 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8), BitVec.extractLsb'_eq_self]

private def frameWords (s : State) : List Word :=
  [value s 29, value s 30, value s 19, value s 20, value s 21, value s 22,
    value s 23, value s 24, value s 25, value s 26, value s 27, value s 28]

private def saveWords (sp : Word) : Nat → Memory → List Word → Memory
  | _, m, [] => m
  | n, m, w :: rest =>
      saveWords sp (n + 1) (m.write64 (sp + BitVec.ofNat 64 (8 * n)) w) rest

private theorem saveWords_other (sp : Word) (after slot : Nat) (m : Memory) (values : List Word)
    (before : slot < after) (bound : after + values.length ≤ 12) :
    (saveWords sp after m values).read64 (sp + BitVec.ofNat 64 (8 * slot)) =
      m.read64 (sp + BitVec.ofNat 64 (8 * slot)) := by
  induction values generalizing after m with
  | nil => rfl
  | cons head rest ih =>
    simp only [saveWords]
    rw [ih (after + 1) _ (by omega) (by simp only [List.length_cons] at bound; omega)]
    exact (wordStable m _ _ head (frameWordsSeparated sp _ _ (by omega)
      (by simp only [List.length_cons] at bound; omega) (by omega))).2.2

private theorem saveWords_at (sp : Word) (offset : Nat) (m : Memory) (values : List Word)
    (index : Nat) (h : index < values.length) (bound : offset + values.length ≤ 12) :
    (saveWords sp offset m values).read64 (sp + BitVec.ofNat 64 (8 * (offset + index))) =
      values[index] := by
  induction values generalizing offset index m with
  | nil => exact (Nat.not_lt_zero _ h).elim
  | cons head rest ih =>
    cases index with
    | zero =>
      simp only [Nat.add_zero, saveWords, List.getElem_cons_zero]
      rw [saveWords_other sp (offset + 1) offset _ rest (by omega)
        (by simp only [List.length_cons] at bound; omega)]
      exact word_roundtrip _ _ _
    | succ index =>
      have idx : index < rest.length := by simp only [List.length_cons] at h; omega
      have total : offset + 1 + rest.length ≤ 12 := by simp only [List.length_cons] at bound; omega
      rw [show offset + (index + 1) = offset + 1 + index by omega]
      exact ih (offset + 1) _ index idx total

private theorem saving_explicit (s : State) :
    saveRegisters s = saveWords (stackBase s) 0 s.mem (frameWords s) := by
  simp only [saveRegisters, savePairWords, saveWords, frameWords, BitVec.add_assoc,
    Nat.reduceAdd, Nat.reduceMul,
    show ∀ sp : Word, sp + BitVec.ofNat 64 0 = sp from BitVec.add_zero,
    show (16 : Word) + 8 = BitVec.ofNat 64 24 by decide,
    show (32 : Word) + 8 = BitVec.ofNat 64 40 by decide,
    show (48 : Word) + 8 = BitVec.ofNat 64 56 by decide,
    show (64 : Word) + 8 = BitVec.ofNat 64 72 by decide,
    show (80 : Word) + 8 = BitVec.ofNat 64 88 by decide]
  rfl

/-- Every saved stack word is the corresponding entry register. -/
theorem saved_register_word (s : State) (i : Fin 12) :
    (saveRegisters s).read64 (stackBase s + BitVec.ofNat 64 (8 * i.val)) =
      (frameWords s)[i.val]'(by exact i.isLt) := by
  rw [saving_explicit]
  have fit : i.val < (frameWords s).length := i.isLt
  have bound : 0 + (frameWords s).length ≤ 12 := by change 0 + 12 ≤ 12; decide
  have eq := saveWords_at (stackBase s) 0 s.mem (frameWords s) i.val fit bound
  simpa only [Nat.zero_add] using eq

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


private theorem saveWords_readable (sp a : Word) (offset : Nat) (m : Memory) (values : List Word)
    (n : Nat) (readable : m.canRead a n = true) :
    (saveWords sp offset m values).canRead a n = true := by
  induction values generalizing offset m with
  | nil => exact readable
  | cons head rest ih =>
    exact ih (offset + 1) _ (write64_canRead m _ a head n readable)

theorem saved_registers_readable (s : State) (a : Word) (n : Nat)
    (readable : s.mem.canRead a n = true) :
    (saveRegisters s).canRead a n = true := by
  rw [saving_explicit]
  exact saveWords_readable (stackBase s) a 0 s.mem (frameWords s) n readable

private theorem saveWords_writable (sp a : Word) (offset : Nat) (m : Memory) (values : List Word)
    (n : Nat) : (saveWords sp offset m values).canWrite a n = m.canWrite a n := by
  induction values generalizing offset m with
  | nil => rfl
  | cons head rest ih =>
    simp only [saveWords, ih, write64_canWrite]

theorem saved_registers_writable (s : State) (a : Word) (n : Nat) :
    (saveRegisters s).canWrite a n = s.mem.canWrite a n := by
  rw [saving_explicit]
  exact saveWords_writable (stackBase s) a 0 s.mem (frameWords s) n

private theorem saveWords_disjoint (base a : Word) (index : Nat) (m : Memory) (values : List Word)
    (frame : Separated a 8 base 96) (bound : index + values.length ≤ 12) :
    (saveWords base index m values).read64 a = m.read64 a := by
  induction values generalizing index m with
  | nil => rfl
  | cons head rest ih =>
    simp only [List.length_cons] at bound
    have apart : Separated a 8 (base + BitVec.ofNat 64 (8 * index)) 8 := by
      intro i hi j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact frame i hi _ (by omega)
    simp only [saveWords]
    rw [ih (index + 1) _ (by omega)]
    exact (wordStable m _ a head apart).2.2

theorem saved_registers_outside (s : State) (a : Word)
    (frame : Separated a 8 (stackBase s) 96) :
    (saveRegisters s).read64 a = s.mem.read64 a := by
  rw [saving_explicit]
  have bound : 0 + (frameWords s).length ≤ 12 := by change 0 + 12 ≤ 12; decide
  exact saveWords_disjoint (stackBase s) a 0 s.mem (frameWords s) frame bound

private theorem saveWords_cell (base a : Word) (index : Nat) (m : Memory) (values : List Word)
    (frame : ∀ i, i < 96 → a ≠ base + BitVec.ofNat 64 i)
    (bound : index + values.length ≤ 12) :
    (saveWords base index m values).cells a = m.cells a := by
  induction values generalizing index m with
  | nil => rfl
  | cons head rest ih =>
    simp only [List.length_cons] at bound
    simp only [saveWords]
    rw [ih (index + 1) _ (by omega)]
    apply stableCell
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact frame _ (by omega)

theorem saved_registers_cell (s : State) (a : Word)
    (frame : ∀ i, i < 96 → a ≠ stackBase s + BitVec.ofNat 64 i) :
    (saveRegisters s).cells a = s.mem.cells a := by
  rw [saving_explicit]
  have bound : 0 + (frameWords s).length ≤ 12 := by change 0 + 12 ≤ 12; decide
  exact saveWords_cell (stackBase s) a 0 s.mem (frameWords s) frame bound

theorem saved_frame_word (s : State) (reg : BitVec 5)
    (lo : 19 ≤ reg.toNat) (hi : reg.toNat ≤ 28) :
    (saveRegisters s).read64 (stackBase s + BitVec.ofNat 64 (16 + 8 * (reg.toNat - 19))) =
      value s reg := by
  have eq (n : Nat) (fit : n < 32) (isNat : reg.toNat = n) : reg = BitVec.ofNat 5 n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
    exact isNat
  have possibilities : reg.toNat = 19 ∨ reg.toNat = 20 ∨ reg.toNat = 21 ∨ reg.toNat = 22 ∨
      reg.toNat = 23 ∨ reg.toNat = 24 ∨ reg.toNat = 25 ∨ reg.toNat = 26 ∨
      reg.toNat = 27 ∨ reg.toNat = 28 := by omega
  rcases possibilities with h | h | h | h | h | h | h | h | h | h
  · rw [eq 19 (by decide) h]
    exact saved_register_word s ⟨2, by decide⟩
  · rw [eq 20 (by decide) h]
    exact saved_register_word s ⟨3, by decide⟩
  · rw [eq 21 (by decide) h]
    exact saved_register_word s ⟨4, by decide⟩
  · rw [eq 22 (by decide) h]
    exact saved_register_word s ⟨5, by decide⟩
  · rw [eq 23 (by decide) h]
    exact saved_register_word s ⟨6, by decide⟩
  · rw [eq 24 (by decide) h]
    exact saved_register_word s ⟨7, by decide⟩
  · rw [eq 25 (by decide) h]
    exact saved_register_word s ⟨8, by decide⟩
  · rw [eq 26 (by decide) h]
    exact saved_register_word s ⟨9, by decide⟩
  · rw [eq 27 (by decide) h]
    exact saved_register_word s ⟨10, by decide⟩
  · rw [eq 28 (by decide) h]
    exact saved_register_word s ⟨11, by decide⟩

end Quic.DetectLoss.ARM64
