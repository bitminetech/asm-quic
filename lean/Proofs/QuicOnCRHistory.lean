import Proofs.QuicOnCRWalk

namespace Quic.OnCR
open Registered
open EthLib.Networking.Quic.Tls Wire
open Quic.HeapAlloc (Bytes)
open Quic.SigalgsOk (uint16 uint16_bound containsP256)

variable {b : Buffers} {r s : Bytes} {i z a v k n p d : Nat}

/-- The rescanned prefix has been parsed in both input windows, and
every recorded header is followed by its full payload. -/
inductive History (b : Buffers) (r s : Bytes) : Nat → Nat → List Extension → Prop where
  | nil (p : Nat) : History b r s p p []
  | cons {p i : Nat} {e : Extension} {xs : List Extension} {d : Nat}
      (kind : two b.stop r s p e.kind.val)
      (size : two b.stop r s (p+2) d)
      (tail : History b r s (p+4+d) i xs) :
      History b r s p i (e :: xs)

theorem History.ordered {xs : List Extension} (h : History b r s p i xs) :
    p + xs.length ≤ i := by
  induction h with
  | nil => simp
  | cons _ _ _ ih => simp only [List.length_cons]; omega

theorem History.snoc {xs : List Extension} {e : Extension} (h : History b r s p i xs)
    (kind : two b.stop r s i e.kind.val) (size : two b.stop r s (i+2) d) :
    History b r s p (i+4+d) (xs ++ [e]) := by
  induction h with
  | nil => exact .cons kind size (.nil _)
  | cons head len _ ih => exact .cons head len (ih kind size)

theorem scan_prefix {xs : List Extension} (q : CodePoint) (h : History b r s p i xs)
    (hi : i ≤ 4080) :
    Walk b r s (.scan i z a v q.val n p)
      (if (kinds xs).contains q then .duplicate z a n else .place i z a v q.val n)
      (3 * xs.length + 1) := by
  induction h with
  | nil p =>
    simp only [kinds, List.map_nil, List.contains_nil, Bool.false_eq_true, if_false]
    have step := Hop.scan (b := b) (r := r) (s := s) (z := z) (a := a)
      (v := v) (k := q.val) (n := n) (i := p) (p := p) (by omega) (by omega)
    rw [if_pos rfl] at step
    exact .step step
  | @cons p i e xs d kind size tail ih =>
    have bound := tail.ordered
    have eq := Hop.scan (b := b) (r := r) (s := s) (z := z) (a := a)
      (v := v) (k := q.val) (n := n) (i := i) (p := p) (by omega) (by omega)
    rw [if_neg (by omega)] at eq
    have qmax : q.val < 65536 := q.isLt
    have test := eq.thenHop (.prior (by omega) kind)
    by_cases hit : e.kind = q
    · rw [if_pos (congrArg Fin.val hit)] at test
      rw [if_pos (by simp [kinds, hit])]
      exact test.bound (by simp; omega)
    · rw [if_neg (fun he => hit (Fin.ext he))] at test
      have passed := test.thenHop (.past size)
      have skip : (kinds (e::xs)).contains q = (kinds xs).contains q := by
        simp [kinds, Ne.symm hit]
      rw [skip]
      exact (passed.append (ih hi)).bound (by simp; omega)

end Quic.OnCR
