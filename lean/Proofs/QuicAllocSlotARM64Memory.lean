import Proofs.QuicAllocSlotARM64Fetch
import Std.Tactic.BVDecide

namespace Quic.AllocSlot.ARM64
open Arm64 Quic.Baseline Registered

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

@[simp] theorem writable_write32 (m : Memory) (a q : Word) (v : BitVec 32) (n : Nat) :
    (m.write32 a v).canWrite q n = m.canWrite q n := by
  simp [Memory.canWrite, Memory.write32, allPerm_write8]

@[simp] theorem writable_write64 (m : Memory) (a q v : Word) (n : Nat) :
    (m.write64 a v).canWrite q n = m.canWrite q n := by
  simp [Memory.canWrite, Memory.write64, allPerm_write8]

def CodeApart (base addr : Word) (width : Nat) : Prop :=
  ∀ i, i < width → ∀ j, j < image.length →
    addr + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j

private theorem image_write8 {base pointer : Word} {m : Memory}
    (loaded : HasImage base m) (apart : CodeApart base pointer 1) (byte : BitVec 8) :
    HasImage base (m.write8 pointer byte) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let address := base + BitVec.ofNat 64 (4 * i.val)
  have distinct (j : Nat) (small : j < 4) : address + BitVec.ofNat 64 j ≠ pointer := by
    unfold address
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    symm
    have bound : i.val < 24 := i.isLt
    have away := apart 0 (by decide) (4 * i.val + j) (by change 4 * i.val + j < 96; omega)
    simpa using away
  have cell (j : Nat) (small : j < 4) :
      (m.write8 pointer byte).cells (address + BitVec.ofNat 64 j) =
        m.cells (address + BitVec.ofNat 64 j) := by
    simp [Memory.write8, distinct j small]
  have p0 : (m.write8 pointer byte).cells address = m.cells address := by simpa using cell 0 (by decide)
  have p1 := cell 1 (by decide)
  have p2 := cell 2 (by decide)
  have p3 := cell 3 (by decide)
  change address.toNat % 4 = 0 ∧ (m.write8 pointer byte).canExec address 4 = true ∧
    (m.write8 pointer byte).read32 address = words[i.val]
  have sameWord : (m.write8 pointer byte).read32 address = m.read32 address := by
    simp only [Memory.read32, Memory.read8, BitVec.add_zero]
    rw [p0, p1, p2, p3]
  have sameExec : (m.write8 pointer byte).canExec address 4 = m.canExec address 4 := by
    simp [Memory.canExec, allPerm_write8]
  exact ⟨align, sameExec.trans executable, sameWord.trans word⟩

private theorem apartByte {base pointer : Word} {width : Nat}
    (apart : CodeApart base pointer width) (i : Nat) (hi : i < width) :
    CodeApart base (pointer + BitVec.ofNat 64 i) 1 := by
  intro k hk j hj
  have : k = 0 := by omega
  subst k
  simpa using apart i hi j hj

theorem image_write32 {base pointer : Word} {m : Memory}
    (loaded : HasImage base m) (apart : CodeApart base pointer 4) (value : BitVec 32) :
    HasImage base (m.write32 pointer value) := by
  simp only [Memory.write32]
  refine image_write8 ?_ (apartByte apart 3 (by decide)) _
  refine image_write8 ?_ (apartByte apart 2 (by decide)) _
  refine image_write8 ?_ (apartByte apart 1 (by decide)) _
  exact image_write8 loaded (apartByte apart 0 (by decide)) _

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


private theorem read8_write8_same (m : Memory) (p : Word) (v : BitVec 8) :
    (m.write8 p v).read8 p = v := by
  simp [Memory.read8, Memory.write8]

private theorem read8_write8_other (m : Memory) (p q : Word) (v : BitVec 8) (out : q ≠ p) :
    (m.write8 p v).read8 q = m.read8 q := by
  simp [Memory.read8, Memory.write8, out]

private theorem read8_write32_other (m : Memory) (p q : Word) (v : BitVec 32)
    (outside : ∀ k : Nat, k < 4 → q ≠ p + BitVec.ofNat 64 k) :
    (m.write32 p v).read8 q = m.read8 q := by
  unfold Memory.write32
  rw [read8_write8_other _ _ _ _ (outside 3 (by decide)), read8_write8_other _ _ _ _ (outside 2 (by decide)), read8_write8_other _ _ _ _ (outside 1 (by decide)), read8_write8_other _ _ _ _ (outside 0 (by decide))]

private theorem read8_write32_same (m : Memory) (p : Word) (v : BitVec 32) (k : Nat) (lt : k < 4) :
    (m.write32 p v).read8 (p + BitVec.ofNat 64 k) = v.extractLsb' (8*k) 8 := by
  have different (i j : Word) (h : i ≠ j) : p + i ≠ p + j := by
    intro eq
    apply h
    bv_omega
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases with h | h | h | h <;> subst k <;>
    simp [Memory.write32, read8_write8_same, read8_write8_other, different]

theorem write32_bytes (m : Memory) (p : Nat) (v : BitVec 32) (fits : p+4 ≤ 2^64) :
    bytes (m.write32 (BitVec.ofNat 64 p) v) =
      fun q => if p ≤ q ∧ q < p+4 then UInt8.ofBitVec (v.extractLsb' (8*(q-p)) 8) else bytes m q := by
  funext q
  by_cases written : p ≤ q ∧ q < p+4
  · have byteIdx : q - p < 4 := by omega
    have addr : BitVec.ofNat 64 q = BitVec.ofNat 64 p + BitVec.ofNat 64 (q-p) := by
      rw [← BitVec.ofNat_add, show p+(q-p) = q by omega]
    rw [if_pos written]
    unfold bytes
    rw [if_pos (by omega), addr, read8_write32_same _ _ _ _ byteIdx]
  · rw [if_neg written]
    unfold bytes
    by_cases representable : q < 2^64
    · rw [if_pos representable, if_pos representable, read8_write32_other]
      intro k hk eq
      rw [← BitVec.ofNat_add] at eq
      have natEq := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt representable,
        Nat.mod_eq_of_lt (show p+k < 2^64 by omega)] at natEq
      exact written ⟨by omega, by omega⟩
    · rw [if_neg representable, if_neg representable]

private theorem read8_write64_other (m : Memory) (p q : Word) (v : Word)
    (outside : ∀ k : Nat, k < 8 → q ≠ p + BitVec.ofNat 64 k) :
    (m.write64 p v).read8 q = m.read8 q := by
  unfold Memory.write64
  rw [read8_write8_other _ _ _ _ (outside 7 (by decide)), read8_write8_other _ _ _ _ (outside 6 (by decide)), read8_write8_other _ _ _ _ (outside 5 (by decide)), read8_write8_other _ _ _ _ (outside 4 (by decide)), read8_write8_other _ _ _ _ (outside 3 (by decide)), read8_write8_other _ _ _ _ (outside 2 (by decide)), read8_write8_other _ _ _ _ (outside 1 (by decide)), read8_write8_other _ _ _ _ (outside 0 (by decide))]

private theorem read8_write64_same (m : Memory) (p : Word) (v : Word) (k : Nat) (lt : k < 8) :
    (m.write64 p v).read8 (p + BitVec.ofNat 64 k) = v.extractLsb' (8*k) 8 := by
  have different (i j : Word) (h : i ≠ j) : p + i ≠ p + j := by
    intro eq
    apply h
    bv_omega
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst k <;>
    simp [Memory.write64, read8_write8_same, read8_write8_other, different]

theorem write64_bytes (m : Memory) (p : Nat) (v : Word) (fits : p+8 ≤ 2^64) :
    bytes (m.write64 (BitVec.ofNat 64 p) v) =
      fun q => if p ≤ q ∧ q < p+8 then UInt8.ofBitVec (v.extractLsb' (8*(q-p)) 8) else bytes m q := by
  funext q
  by_cases written : p ≤ q ∧ q < p+8
  · have byteIdx : q - p < 8 := by omega
    have addr : BitVec.ofNat 64 q = BitVec.ofNat 64 p + BitVec.ofNat 64 (q-p) := by
      rw [← BitVec.ofNat_add, show p+(q-p) = q by omega]
    rw [if_pos written]
    unfold bytes
    rw [if_pos (by omega), addr, read8_write64_same _ _ _ _ byteIdx]
  · rw [if_neg written]
    unfold bytes
    by_cases representable : q < 2^64
    · rw [if_pos representable, if_pos representable, read8_write64_other]
      intro k hk eq
      rw [← BitVec.ofNat_add] at eq
      have natEq := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt representable,
        Nat.mod_eq_of_lt (show p+k < 2^64 by omega)] at natEq
      exact written ⟨by omega, by omega⟩
    · rw [if_neg representable, if_neg representable]

end Quic.AllocSlot.ARM64
