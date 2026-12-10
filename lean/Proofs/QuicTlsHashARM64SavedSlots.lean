import Proofs.QuicTlsHashARM64SaveMemory
import Proofs.QuicTlsHashARM64Memory
namespace Quic.TlsHash.ARM64
open Arm64

def slot (base : BitVec 64) (i : Nat) : BitVec 64 := base + BitVec.ofNat 64 (8 * i)

theorem slots_disjoint (base : BitVec 64) {i j : Nat} (different : i ≠ j) (first : i < 12) (second : j < 12) :
    ∀ k < 8, ∀ l < 8, slot base i + BitVec.ofNat 64 k ≠ slot base j + BitVec.ofNat 64 l := by
  intro k hk l hl eq
  unfold slot at eq
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at eq
  have h := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp eq)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 8 * i + k < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 8 * j + l < 2 ^ 64 by omega)] at h
  omega

theorem slot_read_after_other_write (m : Memory) (base : BitVec 64) (i j : Nat) (x : BitVec 64)
    (different : i ≠ j) (first : i < 12) (second : j < 12) :
    (m.write64 (slot base j) x).read64 (slot base i) = m.read64 (slot base i) := by
  apply read64_agrees
  intro k hk
  apply write64_outside
  intro l hl
  exact slots_disjoint base different first second k hk l hl
end Quic.TlsHash.ARM64
