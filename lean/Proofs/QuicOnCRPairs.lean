import Proofs.QuicOnCRWalk

namespace Quic.OnCR
open Registered
open EthLib.Networking.Quic.Tls Wire
open Quic.HeapAlloc (Bytes)
open Quic.SigalgsOk (uint16 uint16_bound containsP256)

variable {b : Buffers} {r s : Bytes} {i z a v k n p d : Nat}

/-- Both inputs contain this exposed sequence of complete signature pairs. -/
inductive Pairs (b : Buffers) (r s : Bytes) : Nat → List UInt8 → Prop where
  | nil (p) : Pairs b r s p []
  | cons {p x y xs} (first : two b.stop r s p (uint16 x y))
      (rest : Pairs b r s (p+2) xs) : Pairs b r s p (x::y::xs)

theorem pair_match (x y : UInt8) :
    (x == 4 && y == 3) = decide (uint16 x y = 1027) := by
  have hx : x.toNat < 256 := x.toBitVec.isLt
  have hy : y.toNat < 256 := y.toBitVec.isLt
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, uint16]
  rw [← UInt8.toNat_inj, ← UInt8.toNat_inj (a := y)]
  change x.toNat = 4 ∧ y.toNat = 3 ↔ _
  omega

theorem walk_pairs {xs : List UInt8} (h : Pairs b r s p xs)
    (endAt : p + xs.length = n) (hi : n ≤ 4080) (hne : xs ≠ []) :
    Walk b r s (.scheme z a n p)
      (.next z a (if containsP256 xs then 0 else mismatch) n) (xs.length + 1) := by
  induction h with
  | nil => contradiction
  | @cons p x y xs first rest ih =>
    have check := Hop.scheme (z := z) (a := a) (n := n) (b := b) first
    simp only [List.length_cons] at endAt ⊢
    rw [containsP256, pair_match]
    by_cases hit : uint16 x y = 1027
    · rw [if_pos hit] at check
      simp only [hit, decide_true, Bool.true_or, if_true]
      exact (check.thenHop .found).bound (by omega)
    · rw [if_neg hit] at check
      simp only [hit, decide_false, Bool.false_or]
      have step := check.thenHop (.more (by omega) (by omega))
      by_cases done : xs = []
      · subst xs
        simp only [List.length_nil] at endAt
        rw [if_neg (by omega)] at step
        exact step.thenHop .last
      · have := List.length_pos_iff.mpr done
        rw [if_pos (by omega)] at step
        exact (step.append (ih (by omega) done)).bound (by omega)

end Quic.OnCR
