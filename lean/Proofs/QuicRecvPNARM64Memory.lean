import Proofs.QuicRecvPNARM64Bindings
import Std.Tactic.BVDecide

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Linked (addr)

set_option maxRecDepth 1000000

private theorem write8NotLazy (m : Memory) (a q : Word) (v : BitVec 8)
    (h : m.isLazyFree q = false) : (m.write8 a v).isLazyFree q = false := by
  by_cases eq : q = a
  · subst q
    unfold Memory.isLazyFree Memory.write8 Memory.rawPerm
    simp only [ite_true]
    cases hm : m.cells a with
    | none => rfl
    | some cell =>
      rcases cell with ⟨p, byte⟩
      cases p <;> rfl
  · simpa [Memory.isLazyFree, Memory.write8, eq] using h

private theorem write8NonLazy (m : Memory) (a q : Word) (v : BitVec 8) (n : Nat)
    (h : m.allNoLazyFree q n = true) : (m.write8 a v).allNoLazyFree q n = true := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at ⊢ h
    exact ⟨write8NotLazy m a q v h.1, ih _ h.2⟩

theorem write64CanRead (m : Memory) (p q v : Word) (n : Nat)
    (h : m.canRead q n = true) : (m.write64 p v).canRead q n = true := by
  rw [Memory.canRead, Bool.and_eq_true, write64Permissions] at ⊢
  rw [Memory.canRead, Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  unfold Memory.write64
  repeat' apply write8NonLazy
  exact h.2

private theorem byteOnWrite8 (m : Memory) (p : Address) (v : BitVec 8) :
    (m.write8 p v).read8 p = v := by
  simp [Memory.read8, Memory.write8]

private theorem byteOutsideWrite8 (m : Memory) (q p : Address) (v : BitVec 8) (away : q ≠ p) :
    (m.write8 p v).read8 q = m.read8 q := by
  simp [Memory.read8, Memory.write8, away]

theorem byteOnWrite64 (m : Memory) (p v : Word) (i : Nat) (hi : i < 8) :
    (m.write64 p v).read8 (addr p i) = v.extractLsb' (8 * i) 8 := by
  have ne (j k : Word) (h : j ≠ k) : p + j ≠ p + k := by
    intro eq
    apply h
    bv_omega
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [addr, Memory.write64, byteOnWrite8, byteOutsideWrite8, ne]

theorem wordOnWrite64 (m : Memory) (p v : Word) : (m.write64 p v).read64 p = v := by
  have same (i : Nat) (hi : i < 8) :=
    byteOnWrite64 m p v i hi
  have h0 := same 0 (by decide)
  have h1 := same 1 (by decide)
  have h2 := same 2 (by decide)
  have h3 := same 3 (by decide)
  have h4 := same 4 (by decide)
  have h5 := same 5 (by decide)
  have h6 := same 6 (by decide)
  have h7 := same 7 (by decide)
  change (m.write64 p v).read8 (p + 0#64) = _ at h0
  change (m.write64 p v).read8 (p + 1#64) = _ at h1
  change (m.write64 p v).read8 (p + 2#64) = _ at h2
  change (m.write64 p v).read8 (p + 3#64) = _ at h3
  change (m.write64 p v).read8 (p + 4#64) = _ at h4
  change (m.write64 p v).read8 (p + 5#64) = _ at h5
  change (m.write64 p v).read8 (p + 6#64) = _ at h6
  change (m.write64 p v).read8 (p + 7#64) = _ at h7
  simp only [Memory.read64, h0, h1, h2, h3, h4, h5, h6, h7]
  bv_decide

theorem wordOutsideWrite64 (m : Memory) (p q v : Word)
    (apart : ∀ i < 8, ∀ j < 8, addr q i ≠ addr p j) :
    (m.write64 p v).read64 q = m.read64 q := by
  have same (i : Nat) (hi : i < 8) := write64StableCell m p (addr q i) v (apart i hi)
  have h0 := same 0 (by decide)
  have h1 := same 1 (by decide)
  have h2 := same 2 (by decide)
  have h3 := same 3 (by decide)
  have h4 := same 4 (by decide)
  have h5 := same 5 (by decide)
  have h6 := same 6 (by decide)
  have h7 := same 7 (by decide)
  change (m.write64 p v).cells (q + 0#64) = _ at h0
  change (m.write64 p v).cells (q + 1#64) = _ at h1
  change (m.write64 p v).cells (q + 2#64) = _ at h2
  change (m.write64 p v).cells (q + 3#64) = _ at h3
  change (m.write64 p v).cells (q + 4#64) = _ at h4
  change (m.write64 p v).cells (q + 5#64) = _ at h5
  change (m.write64 p v).cells (q + 6#64) = _ at h6
  change (m.write64 p v).cells (q + 7#64) = _ at h7
  simp only [Memory.read64, Memory.read8, h0, h1, h2, h3, h4, h5, h6, h7]
  rfl

def memoryBytes (m : Memory) : ByteMemory :=
  fun a => UInt8.ofBitVec (m.read8 (BitVec.ofNat 64 a))

private theorem byteAppend (a : BitVec n) (b : BitVec 8) :
    (a ++ b).toNat = a.toNat * 256 + b.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]

private theorem combine64 (a b c d e f g h : Nat) :
    ((((((h * 256 + g) * 256 + f) * 256 + e) * 256 + d) * 256 + c) * 256 + b) * 256 + a =
      a * 256^0 + (b * 256^1 + (c * 256^2 + (d * 256^3 + (e * 256^4 +
        (f * 256^5 + (g * 256^6 + (h * 256^7 + 0))))))) := by
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.reducePow, Nat.reduceMul, Nat.mul_one, Nat.add_zero]
  ac_rfl

private theorem read64Nat (m : Memory) (a : Address) :
    (m.read64 a).toNat =
      ((m.read8 (a + 0#64)).toNat * 256^0 + ((m.read8 (a + 1#64)).toNat * 256^1 +
      ((m.read8 (a + 2#64)).toNat * 256^2 + ((m.read8 (a + 3#64)).toNat * 256^3 +
      ((m.read8 (a + 4#64)).toNat * 256^4 + ((m.read8 (a + 5#64)).toNat * 256^5 +
      ((m.read8 (a + 6#64)).toNat * 256^6 + ((m.read8 (a + 7#64)).toNat * 256^7 + 0)))))))) := by
  rw [Memory.read64]
  simp only [byteAppend]
  exact combine64 _ _ _ _ _ _ _ _

private theorem expandEight (f : Nat → Nat) :
    ((List.range 8).map f).sum =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + 0))))))) := by
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] from rfl]
  rfl

private theorem readWordExpansion (memory : ByteMemory) (a : Nat) :
    readWord memory a =
      ((memory (a + 0)).toNat * 256^0 + ((memory (a + 1)).toNat * 256^1 +
      ((memory (a + 2)).toNat * 256^2 + ((memory (a + 3)).toNat * 256^3 +
      ((memory (a + 4)).toNat * 256^4 + ((memory (a + 5)).toNat * 256^5 +
      ((memory (a + 6)).toNat * 256^6 + ((memory (a + 7)).toNat * 256^7 + 0)))))))) :=
  expandEight (fun i => (memory (a + i)).toNat * 256 ^ i)

private theorem byteAtNat (m : Memory) (a i : Nat) :
    (memoryBytes m (a + i)).toNat = (m.read8 (BitVec.ofNat 64 a + BitVec.ofNat 64 i)).toNat := by
  rw [memoryBytes, UInt8.toNat_ofBitVec, BitVec.ofNat_add]

theorem read64Bytes (m : Memory) (address : Nat) :
    (m.read64 (BitVec.ofNat 64 address)).toNat = readWord (memoryBytes m) address := by
  rw [readWordExpansion]
  rw [byteAtNat m address 0, byteAtNat m address 1, byteAtNat m address 2, byteAtNat m address 3,
    byteAtNat m address 4, byteAtNat m address 5, byteAtNat m address 6, byteAtNat m address 7]
  exact read64Nat m (BitVec.ofNat 64 address)


theorem byteOfExtract (v : Word) (j : Nat) :
    (byteOf v.toNat j).toBitVec = v.extractLsb' (8 * j) 8 := by
  apply BitVec.eq_of_toNat_eq
  simp [byteOf, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

end Quic.RecvPN.ARM64
