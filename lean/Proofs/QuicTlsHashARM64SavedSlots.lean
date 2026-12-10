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
def saveOrder : Nat → Reg × Reg
  | 0 => (.gpr 29, .lr)
  | 1 => (.gpr 19, .gpr 20)
  | 2 => (.gpr 21, .gpr 22)
  | 3 => (.gpr 23, .gpr 24)
  | 4 => (.gpr 25, .gpr 26)
  | _ => (.gpr 27, .gpr 28)

def savedMemory (s : State) (base : BitVec 64) : Nat → Memory
  | 0 => s.mem
  | n+1 => ((savedMemory s base n).write64 (slot base (2*n)) (s.readReg64 (saveOrder n).1)).write64
      (slot base (2*n+1)) (s.readReg64 (saveOrder n).2)

theorem saved_pair (s : State) (base : BitVec 64) (n : Nat) (fit : n ≤ 6) {k : Nat} (inside : k < n) :
    (savedMemory s base n).read64 (slot base (2*k)) = s.readReg64 (saveOrder k).1 ∧
    (savedMemory s base n).read64 (slot base (2*k+1)) = s.readReg64 (saveOrder k).2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [savedMemory]
    by_cases last : k = n
    · subst k
      constructor
      · rw [slot_read_after_other_write _ _ _ _ _ (by omega) (by omega) (by omega), word_roundtrip]
      · exact word_roundtrip _ _ _
    · have ⟨a,b⟩ := ih (by omega) (by omega : k < n)
      constructor
      · rw [slot_read_after_other_write _ _ _ _ _ (by omega) (by omega) (by omega),
          slot_read_after_other_write _ _ _ _ _ (by omega) (by omega) (by omega)]
        exact a
      · rw [slot_read_after_other_write _ _ _ _ _ (by omega) (by omega) (by omega),
          slot_read_after_other_write _ _ _ _ _ (by omega) (by omega) (by omega)]
        exact b
end Quic.TlsHash.ARM64
