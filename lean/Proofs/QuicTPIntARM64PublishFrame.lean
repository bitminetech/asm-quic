import Expected.QuicTPIntARM64PublishFrame
import Proofs.QuicTPIntARM64StageFrame

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

private def chunk (m : Memory) (src dst : Word) (wide : Bool) : Memory :=
  if wide then m.write64 dst (m.read64 src) else m.write8 dst (m.read8 src)

private theorem outsideChunk (m : Memory) (src dst a : Word) (wide : Bool)
    (out : ¬ InSpan a dst (publishWidth wide)) : (chunk m src dst wide).cells a = m.cells a := by
  cases wide
  · have ne : a ≠ dst := fun eq => out ⟨0, by decide, by simpa [copyAt] using eq⟩
    simp [chunk, Memory.write8, ne]
  · exact frameWord _ _ _ _ out

private theorem addAt (a : Word) (i j : Nat) :
    copyAt (copyAt a i) j = copyAt a (i+j) := by
  simp [copyAt, BitVec.ofNat_add, BitVec.add_assoc]

private theorem chunkRead (m : Memory) (src dst : Word) (wide : Bool)
    (i : Nat) (inside : i < publishWidth wide) :
    (chunk m src dst wide).read8 (copyAt dst i) = m.read8 (copyAt src i) := by
  cases wide
  · have eq : i = 0 := by simp [publishWidth] at inside; omega
    subst i
    simp [chunk, copyAt, Memory.read8, Memory.write8]
  · simp [publishWidth] at inside
    have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    have same (m : Memory) (p : Word) (b : BitVec 8) :
        (m.write8 p b).read8 p = b := by simp [Memory.read8, Memory.write8]
    have other (m : Memory) (p q : Word) (b : BitVec 8) (h : q ≠ p) :
        (m.write8 p b).read8 q = m.read8 q := by simp [Memory.read8, Memory.write8, h]
    have diff (j k : BitVec 64) (h : j ≠ k) : dst+j ≠ dst+k := by bv_omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [chunk, copyAt, Memory.read64, Memory.write64, same, other, diff]
    all_goals
      generalize m.read8 (src) = b0
      generalize m.read8 (src + 1#64) = b1
      generalize m.read8 (src + 2#64) = b2
      generalize m.read8 (src + 3#64) = b3
      generalize m.read8 (src + 4#64) = b4
      generalize m.read8 (src + 5#64) = b5
      generalize m.read8 (src + 6#64) = b6
      generalize m.read8 (src + 7#64) = b7
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.truncate, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
        BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
      repeat first
        | rw [BitVec.getLsbD_append]
        | rw [if_pos (by omega)]
        | rw [if_neg (by omega)]
      have pos : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases pos with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem publicationFrame (src dst : Word) (wide : Bool) (n : Nat) (m : Memory)
    (bound : n ≤ 24) (separate : ∀ i, i < n → ¬ InSpan (copyAt src i) dst n) :
    (∀ i, i < n → (publicationMemory src dst wide n m).read8 (copyAt dst i) =
      m.read8 (copyAt src i)) ∧
    (∀ a, ¬ InSpan a dst n → (publicationMemory src dst wide n m).cells a = m.cells a) := by
  rw [publicationMemory]
  by_cases step : publishWidth wide ≤ n
  · rw [if_pos step]
    let w := publishWidth wide
    have wp : 0 < w := by cases wide <;> decide
    have shifted (a : Word) (h : ¬ InSpan a dst n) :
        ¬ InSpan a (copyAt dst w) (n-w) := by
      intro ⟨i, hi, eq⟩
      exact h ⟨w+i, by omega, eq.trans (addAt _ _ _)⟩
    have hchunk (a : Word) (h : ¬ InSpan a dst n) : ¬ InSpan a dst w := by
      intro ⟨i, hi, eq⟩
      exact h ⟨i, by omega, eq⟩
    change _ ∧ (∀ a, ¬ InSpan a dst n →
      (publicationMemory (copyAt src w) (copyAt dst w) wide (n-w) (chunk m src dst wide)).cells a = m.cells a)
    obtain ⟨tailBytes, tailFrame⟩ := publicationFrame (copyAt src w) (copyAt dst w)
      wide (n-w) (chunk m src dst wide) (by omega) (by
        intro i hi
        rw [addAt]
        exact shifted _ (separate _ (by omega)))
    constructor
    · intro i hi
      change (publicationMemory (copyAt src w) (copyAt dst w) wide (n-w) (chunk m src dst wide)).read8
        (copyAt dst i) = m.read8 (copyAt src i)
      by_cases first : i < w
      · have outside : ¬ InSpan (copyAt dst i) (copyAt dst w) (n-w) := by
          intro ⟨j, hj, eq⟩
          rw [addAt] at eq
          have cancel : BitVec.ofNat 64 i = BitVec.ofNat 64 (w+j) := by
            unfold copyAt at eq
            bv_omega
          have vals := congrArg BitVec.toNat cancel
          simp only [BitVec.toNat_ofNat] at vals
          omega
        have preserve := tailFrame _ outside
        simp only [Memory.read8, preserve]
        exact chunkRead m src dst wide i first
      · let j := i-w
        have jbound : j < n-w := by omega
        have eq : w+j = i := by omega
        have bytes := tailBytes j jbound
        rw [addAt, addAt, eq] at bytes
        rw [bytes]
        simp only [Memory.read8, outsideChunk m src dst _ wide (hchunk _ (separate i hi))]
    · intro a out
      exact (tailFrame a (shifted a out)).trans (outsideChunk m src dst a wide (hchunk a out))
  · rw [if_neg step]
    cases wide
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have zero : n = 0 := by simp [publishWidth] at step; omega
      subst n
      simp
    · simp only [↓reduceIte]
      exact publicationFrame src dst false n m bound separate
termination_by 2*n + (if wide then 1 else 0)
decreasing_by all_goals cases wide <;> simp [publishWidth] at * <;> omega

theorem publish_frame_equal : PublishFrameExpected := publicationFrame

end Quic.TPInt.ARM64
