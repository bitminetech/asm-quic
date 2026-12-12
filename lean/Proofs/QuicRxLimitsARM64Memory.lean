import Proofs.QuicRxLimitsARM64Steps
import Proofs.QuicRxLimitsGeometry

namespace Quic.RxLimits.ARM64

open Arm64 Baseline

theorem storeOther (m : Memory) (p a : Address) (v : Word)
    (apart : ∀ i, i < 8 → a ≠ address p i) : (m.write64 p v).cells a = m.cells a := by
  have a0 : a ≠ p + 0#64 := apart 0 (by decide)
  have a1 : a ≠ p + 1#64 := apart 1 (by decide)
  have a2 : a ≠ p + 2#64 := apart 2 (by decide)
  have a3 : a ≠ p + 3#64 := apart 3 (by decide)
  have a4 : a ≠ p + 4#64 := apart 4 (by decide)
  have a5 : a ≠ p + 5#64 := apart 5 (by decide)
  have a6 : a ≠ p + 6#64 := apart 6 (by decide)
  have a7 : a ≠ p + 7#64 := apart 7 (by decide)
  simp only [Memory.write64, Memory.write8, if_neg a0, if_neg a1, if_neg a2,
    if_neg a3, if_neg a4, if_neg a5, if_neg a6, if_neg a7]

private theorem permWrite8 (m : Memory) (p a : Address) (v : BitVec 8) :
    (m.write8 p v).perm a = m.perm a := by
  by_cases h : a = p
  · subst a
    cases e : m.cells p with
    | none => simp [Memory.perm, Memory.write8, Memory.rawPerm, e]
    | some cell =>
      obtain ⟨perms, byte⟩ := cell
      cases perms <;> simp [Memory.perm, Memory.write8, Memory.rawPerm, e, Perm.rwx]
  · simp [Memory.perm, Memory.write8, h]

theorem permWrite (m : Memory) (p a : Address) (v : Word) :
    (m.write64 p v).perm a = m.perm a := by simp only [Memory.write64, permWrite8]

theorem preserveImage (base p : Address) (m : Memory) (v : Word)
    (img : HasImage base m)
    (apart : ∀ i, i < 8 → ∀ j, j < 160 → address base j ≠ address p i) :
    HasImage base (m.write64 p v) := by
  intro j
  obtain ⟨aligned, exec, word⟩ := img j
  let pc := site base j.val
  have distinct (k : Nat) (hk : k < 4) (i : Nat) (hi : i < 8) :
      address pc k ≠ address p i := by
    have jBound : j.val < 40 := j.isLt
    have addr : address pc k = address base (4*j.val+k) := by
      simp [pc, site, address, BitVec.ofNat_add, BitVec.add_assoc]
    rw [addr]
    exact apart i hi _ (by omega)
  have cell (k : Nat) (hk : k < 4) :
      (m.write64 p v).cells (address pc k) = m.cells (address pc k) :=
    storeOther m p _ v fun i hi => distinct k hk i hi
  have read (k : Nat) (hk : k < 4) :
      (m.write64 p v).read8 (address pc k) = m.read8 (address pc k) := by
    unfold Memory.read8
    rw [cell k hk]
  refine ⟨aligned, ?_, ?_⟩
  · simpa only [Memory.canExec, Memory.allPerm, permWrite] using exec
  · rw [← word]
    change (m.write64 p v).read32 pc = m.read32 pc
    unfold Memory.read32
    have r0 : (m.write64 p v).read8 (pc + 0#64) = m.read8 (pc + 0#64) := read 0 (by decide)
    have r1 : (m.write64 p v).read8 (pc + 1#64) = m.read8 (pc + 1#64) := read 1 (by decide)
    have r2 : (m.write64 p v).read8 (pc + 2#64) = m.read8 (pc + 2#64) := read 2 (by decide)
    have r3 : (m.write64 p v).read8 (pc + 3#64) = m.read8 (pc + 3#64) := read 3 (by decide)
    simp only [r0, r1, r2, r3]

theorem read8_outside (m : Memory) (p a : Address) (v : Word)
    (outside : ∀ i < 8, a ≠ address p i) :
    (m.write64 p v).read8 a = m.read8 a := by
  unfold Memory.read8
  rw [storeOther m p a v outside]

theorem read64_outside (m : Memory) (p a : Address) (v : Word)
    (outside : ∀ i j, i < 8 → j < 8 → address a i ≠ address p j) :
    (m.write64 p v).read64 a = m.read64 a := by
  have byte (i : Nat) (hi : i < 8) :
      (m.write64 p v).read8 (address a i) = m.read8 (address a i) :=
    read8_outside m p _ v (fun j hj => outside i j hi hj)
  unfold Memory.read64
  simp only [show (m.write64 p v).read8 (a + 0#64) = m.read8 (a + 0#64) from byte 0 (by decide),
    show (m.write64 p v).read8 (a + 1#64) = m.read8 (a + 1#64) from byte 1 (by decide),
    show (m.write64 p v).read8 (a + 2#64) = m.read8 (a + 2#64) from byte 2 (by decide),
    show (m.write64 p v).read8 (a + 3#64) = m.read8 (a + 3#64) from byte 3 (by decide),
    show (m.write64 p v).read8 (a + 4#64) = m.read8 (a + 4#64) from byte 4 (by decide),
    show (m.write64 p v).read8 (a + 5#64) = m.read8 (a + 5#64) from byte 5 (by decide),
    show (m.write64 p v).read8 (a + 6#64) = m.read8 (a + 6#64) from byte 6 (by decide),
    show (m.write64 p v).read8 (a + 7#64) = m.read8 (a + 7#64) from byte 7 (by decide)]

theorem read64_written (m : Memory) (p : Address) (v : Word) :
    (m.write64 p v).read64 p = v := by
  simp [Memory.write64, Memory.write8, Memory.read64, Memory.read8]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (start₂ := 56) (start₁ := 48) (len₁ := 8) (len₂ := 8) rfl,
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (start₂ := 48) (start₁ := 40) (len₁ := 8) (len₂ := 16) rfl,
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (start₂ := 40) (start₁ := 32) (len₁ := 8) (len₂ := 24) rfl,
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (start₂ := 32) (start₁ := 24) (len₁ := 8) (len₂ := 32) rfl,
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (start₂ := 24) (start₁ := 16) (len₁ := 8) (len₂ := 40) rfl,
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (start₂ := 16) (start₁ := 8) (len₁ := 8) (len₂ := 48) rfl,
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (start₂ := 8) (start₁ := 0) (len₁ := 8) (len₂ := 56) rfl]
  simp

theorem write_keeps_grant (m : Memory) (w a : Address) (v : Word) :
    (m.write64 w v).canWrite a 8 = m.canWrite a 8 := by
  simp only [Memory.canWrite, Memory.allPerm, permWrite]

end Quic.RxLimits.ARM64
