import Proofs.QuicFrameNewCidEffect
import Proofs.QuicFrameNewCidSize

namespace Quic.FrameNewCid.Registered

open Quic.HeapAlloc (Bytes readLE Write)
open Quic.StreamDropRx (readLE_bound readLE_succ readLE_agree)
open Quic.Put24.Contract (Profile)
open EthLib.Base.ByteOrder (toLE)

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {b : Buffers} {p : Profile} {m orig : Bytes}


theorem place_in (m : Bytes) (d : Nat) (xs : List UInt8) (i : Nat)
    (lo : d ≤ i) (hi : i < d+xs.length) :
    place m d xs i = xs[i-d]'(by omega) := by
  simp only [place,if_pos (And.intro lo hi),List.getElem?_eq_getElem (show i-d < xs.length by omega),
    Option.getD_some]

theorem place_out (m : Bytes) (d : Nat) (xs : List UInt8) (i : Nat)
    (h : i < d ∨ d+xs.length ≤ i) : place m d xs i = m i := if_neg (by omega)

theorem place_append (m : Bytes) (d : Nat) (xs ys : List UInt8) :
    place m d (xs++ys) = place (place m d xs) (d+xs.length) ys := by
  funext i
  by_cases a : i < d
  · rw [place_out _ _ _ _ (.inl a),place_out _ _ _ _ (.inl (by omega)),place_out _ _ _ _ (.inl a)]
  by_cases b : i < d+xs.length
  · rw [place_in _ _ _ _ (by omega) (by rw [List.length_append];omega),
        place_out _ _ _ _ (.inl b),place_in _ _ _ _ (by omega) b,List.getElem_append_left (by omega)]
  by_cases c : i < d+xs.length+ys.length
  · rw [place_in _ _ _ _ (by omega) (by rw [List.length_append];omega),
        place_in _ _ _ _ (by omega) c,List.getElem_append_right (by omega)]
    simp only [Nat.sub_sub]
  rw [place_out _ _ _ _ (.inr (by rw [List.length_append];omega)),place_out _ _ _ _ (.inr (by omega)),
    place_out _ _ _ _ (.inr (by omega))]

theorem place_comm (m : Bytes) (a d : Nat) (xs ys : List UInt8)
    (apart : a+xs.length ≤ d ∨ d+ys.length ≤ a) :
    place (place m a xs) d ys = place (place m d ys) a xs := by
  funext i
  unfold place
  split <;> split <;> first | rfl | omega

def octets (v : Nat) := (toLE 8 v).toList

@[simp] theorem octets_length (v : Nat) : (octets v).length = 8 := by simp [octets]

theorem place_word (m : Bytes) (a v : Nat) : putWord m a v = place m a (octets v) := by
  funext i
  simp only [putWord,Write.apply,place,octets_length]
  split
  · rename_i h
    have hi : i-a < 8 := by omega
    simp [octets,Vector.getD,hi]
  · rfl

theorem octets_zero : octets 0 = List.replicate 8 0 := by decide +kernel

theorem place_zeros (m : Bytes) (d : Nat) (xs : List UInt8) (n : Nat) (le : xs.length ≤ n) :
    place (place m d (List.replicate n 0)) d xs =
      place m d (xs ++ List.replicate (n-xs.length) 0) := by
  rw [place_append]
  funext i
  by_cases low : i < d
  · simp only [place,if_neg (show ¬(d ≤ i ∧ i < d+xs.length) by omega)]
    split <;> split <;> first | rfl | omega
  by_cases inX : i < d+xs.length
  · rw [place_out _ (d+xs.length) _ i (.inl inX),place_in _ _ _ _ (by omega) inX,
        place_in _ _ _ _ (by omega) inX]
  rw [place_out _ _ _ _ (.inr (by omega))]
  by_cases inN : i < d+n
  · rw [place_in _ _ _ _ (by omega) (by simp;omega),place_in _ _ _ _ (by omega) (by simp;omega)]
    simp
  rw [place_out _ _ _ _ (.inr (by simp;omega)),place_out _ _ _ _ (.inr (by simp;omega)),
      place_out _ _ _ _ (.inr (by omega))]

theorem digit (m : Bytes) (a n i : Nat) (h : i < n) :
    UInt8.ofNat (readLE m a n / 256^i) = m (a+i) := by
  induction i generalizing a n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [readLE_succ,Nat.pow_zero,Nat.div_one,Nat.add_zero]
      apply UInt8.toNat_inj.mp
      have small := UInt8.toNat_lt (m a)
      change ((m a).toNat + 256 * readLE m (a+1) n) % 256 = (m a).toNat
      omega
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have q : readLE m a (n+1) / 256 = readLE m (a+1) n := by
        rw [readLE_succ]
        have small := UInt8.toNat_lt (m a)
        omega
      rw [Nat.pow_succ',← Nat.div_div_eq_div_mul,q,ih (a+1) n (by omega),
          show a+1+i = a+(i+1) by omega]

def segment (m : Bytes) (a n : Nat) := List.ofFn fun i : Fin n => m (a+i.val)

@[simp] theorem segment_length (m : Bytes) (a n : Nat) : (segment m a n).length = n := by
  simp [segment]

theorem octets_read (m : Bytes) (a : Nat) :
    octets (readLE m a 8) = segment m a 8 := by
  apply List.ext_getElem
  · simp
  intro i hi _
  rw [octets_length] at hi
  simp only [segment,List.getElem_ofFn]
  simp [octets,toLE,Nat.shiftRight_eq_div_pow,Nat.pow_mul,
    show (2 : Nat) ^ 8 = 256 by decide,digit m a 8 i hi]

end Quic.FrameNewCid.Registered
