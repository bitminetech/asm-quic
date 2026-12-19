import Proofs.QuicOnCRPairs

namespace Quic.OnCR
open Registered
open EthLib.Networking.Quic.Tls Wire
open Quic.HeapAlloc (Bytes)
open Quic.SigalgsOk (uint16 uint16_bound containsP256)

variable {b : Buffers} {r s : Bytes} {i z a v k n p d : Nat}

structure Slice (r : Bytes) (i : Nat) (xs : List UInt8) : Prop where
  value : ∀ j (h : j < xs.length), r (i+j) = xs[j]

variable {xs : List UInt8}

theorem Slice.first {x : UInt8} (h : Slice r i (x::xs)) : r i = x := by
  simpa using h.value 0 (by simp)

theorem Slice.tail {x : UInt8} (h : Slice r i (x::xs)) : Slice r (i+1) xs := by
  refine ⟨fun j hj => ?_⟩
  rw [show i + 1 + j = i + (j+1) by omega, h.value (j+1) (by simpa)]
  rfl

theorem Slice.atPair {x y : UInt8} (h : Slice r i (x::y::xs)) :
    pair r i = uint16 x y := by
  unfold pair octet
  rw [h.first, h.tail.first]
  rfl

theorem Slice.drop (h : Slice r i xs) (d : Nat) :
    Slice r (i+d) (xs.drop d) := by
  refine ⟨fun j hj => ?_⟩
  rw [Nat.add_assoc, List.getElem_drop, h.value]

theorem Slice.take (h : Slice r i xs) (d : Nat) :
    Slice r i (xs.take d) := by
  refine ⟨fun j hj => ?_⟩
  rw [List.getElem_take, h.value]

theorem as_pairs {p : Nat} {xs : List UInt8} (x : Slice r p xs) (y : Slice s p xs)
    (fit : p + xs.length ≤ b.stop) (even : xs.length % 2 = 0) :
    Pairs b r s p xs := by
  match xs with
  | [] => exact .nil _
  | [_] => simp at even
  | u::v::rest =>
    simp only [List.length_cons] at fit even
    exact .cons ⟨by omega, x.atPair, y.atPair⟩
      (as_pairs x.tail.tail y.tail.tail (by omega) (by omega))
termination_by xs.length

theorem walk_signature (x : Slice r (i+4) xs) (y : Slice s (i+4) xs)
    (endAt : i + 4 + xs.length = n) (hi : n ≤ b.stop) (cap : b.stop ≤ 4080) :
    Walk b r s (.sig i z a n) (.next z a (signature xs) n) (xs.length+5) := by
  have step := Hop.sig (b := b) (r := r) (s := s) (z := z) (a := a)
    (i := i) (n := n) (by omega) (by omega)
  by_cases short : n < i + 8
  · rw [if_pos short] at step
    have no : signature xs = malformed := by
      match xs with
      | [] | [_] => rfl
      | h::l::rest =>
        simp only [List.length_cons] at endAt
        simp [signature, show ¬ 2 ≤ rest.length by omega]
    rw [no]
    exact (Walk.step step).bound (by omega)
  rw [if_neg short] at step
  match xs with
  | [] | [_] => simp at endAt; omega
  | h::l::rest =>
    simp only [List.length_cons] at endAt ⊢
    have len := step.thenHop (.sigLen ⟨by omega, x.atPair, y.atPair⟩)
    have mn : 2 ≤ rest.length := by omega
    have hn := uint16_bound h l
    by_cases odd : uint16 h l % 2 ≠ 0
    · rw [if_pos odd] at len
      rw [signature, if_neg (by omega)]
      exact len.bound (by omega)
    rw [if_neg odd] at len
    have full := len.thenHop (.sigCheck (by omega) (by omega) (by omega))
    by_cases bad : i+6+uint16 h l ≠ n
    · rw [if_pos bad] at full
      rw [signature, if_neg (by omega)]
      exact full.bound (by omega)
    rw [if_neg bad] at full
    have data := as_pairs (b := b) x.tail.tail y.tail.tail (by omega) (by omega)
    have go := walk_pairs (z := z) (a := a) (n := n) data (by omega) (by omega)
      (List.length_pos_iff.mp (by omega))
    rw [signature, if_pos (by omega)]
    exact ((full.thenHop .miss).append go).bound (by omega)

end Quic.OnCR
