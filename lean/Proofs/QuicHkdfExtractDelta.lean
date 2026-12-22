import Proofs.QuicHkdfExtractEncoding

namespace Quic.HkdfExtract

variable {m t u : Reader} {low a b : Addr} {i j k l n : Nat}

def Delta (low : Addr) (i n : Nat) (m t : Reader) : Prop :=
  ∀ a, ¬ within (atByte low i) n a → t a = m a

theorem Delta.refl : Delta low i n m m := fun _ _ => rfl

theorem Delta.trans (h : Delta low i n m t) (g : Delta low i n t u) :
    Delta low i n m u := fun a off => (g _ off).trans (h _ off)

theorem Delta.widen (h : Delta low i j m t) (s : Stack low n)
    (lo : k ≤ i) (hi : i+j ≤ k+l) (bound : i < n) : Delta low k l m t := by
  intro a away
  apply h
  rw [within,s.index bound]
  rw [within,s.index (show k < n by omega)] at away
  omega

theorem Delta.kept (h : Delta low i j m t) (s : Stack low n)
    (start : i < n) (bound : k < n) (apart : i+j ≤ k ∨ k < i) :
    t (atByte low k) = m (atByte low k) := by
  apply h
  rw [within,s.index start,s.index bound]
  omega

theorem Delta.payload (h : Delta low i j m t) (s : Stack low n)
    (start : i < n) (bound : k+32 ≤ n) (apart : i+j ≤ k ∨ k+32 ≤ i) (q : Nat) (hq : q < 32) :
    t (atByte (atByte low k) q) = m (atByte (atByte low k) q) := by
  rw [plus]
  exact h.kept s start (by omega) (by omega)

theorem Delta.source (h : Delta low i j m t) (s : Stack low n)
    (hi : i+j ≤ n) (bound : i < n) (src : Source low n a) (ne : a ≠ 0) (q : Nat) (hq : q < 32) :
    t (atByte a q) = m (atByte a q) :=
  h _ fun hit => src.away ne hq (s.sub (i:=i) (j:=j) bound hi _ hit)

theorem Delta.outside (h : Delta low i j m t) (s : Stack low n)
    (hi : i+j ≤ n) (bound : i < n) (off : ¬ within low n a) :
    t a = m a :=
  h a fun hit => off (s.sub (i:=i) (j:=j) bound hi _ hit)

theorem Stack.segment (h : Stack low n) (start : i < n) (fit : i+j ≤ n) :
    (atByte low i).toNat + j ≤ 2^64 := by
  rw [h.index start]
  have := h.fits
  omega

theorem Stack.avoid (h : Stack low n) (start : i < n) (bound : k+l ≤ n)
    (apart : i+j ≤ k ∨ k+l ≤ i) (hit : within (atByte low i) j a) (x : Nat) (hx : x < l) :
    a ≠ atByte (atByte low k) x := by
  rintro rfl
  rw [within,plus,h.index start,h.index (by omega)] at hit
  omega

end Quic.HkdfExtract
