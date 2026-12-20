import Proofs.QuicOnClientHello
import Proofs.QuicOnClientHelloInstalled
import Expected.QuicOnClientHelloRegions

namespace Quic.OnClientHello.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.TPRead (Wire Context)
open Quic.TPRead.Registered (octets)

variable {b : Buffers} {m : Bytes} {v : Address} {xs ys : Wire}

theorem incoming_size (b : Buffers) (m : Bytes) : (incomingWire b m).length = b.input.size := by
  simp [incomingWire,octets]

theorem short_reference (h : b.input.size < 2) (m : Bytes) (c : Context) (retry : Bool) (prior : OnClientHello.State) :
    reference c retry prior (incomingWire b m) = (306,prior) := by
  rw [← incoming_size b m] at h
  generalize incomingWire b m = wire at h ⊢
  match wire with
  | [] | [_] => rfl
  | _ :: _ :: _ => simp only [List.length_cons] at h; omega

/-- The cursor and every remaining byte lie in the original input interval. -/
structure Span (b : Buffers) (m : Bytes) (v : Address) (xs : Wire) : Prop where
  lower : b.start.toNat ≤ v.toNat
  last : v.toNat + xs.length = b.stop.toNat
  byteAt : ∀ i (hi : i < xs.length), m (v.toNat + i) = xs[i]

theorem whole {p} (g : Geometry p b) (m : Bytes) :
    Span b m b.start (incomingWire b m) := by
  refine ⟨Nat.le_refl _,?_,?_⟩
  · rw [incoming_size]
    exact Nat.add_sub_of_le g.ordered
  · intro i hi
    simp [incomingWire,octets]

theorem Span.advance (h : Span b m v (xs ++ ys)) :
    Span b m (v + BitVec.ofNat 64 xs.length) ys := by
  have last := h.last
  rw [List.length_append] at last
  have low := h.lower
  have next : (v + BitVec.ofNat 64 xs.length).toNat = v.toNat + xs.length := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show xs.length < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  constructor
  · rw [next];omega
  · rw [next];omega
  · intro i hi
    rw [next,Nat.add_assoc,h.byteAt _ (by simp [hi]),List.getElem_append_right (by omega)]
    simp

theorem Span.location (h : Span b m v xs) {i : Nat} (hi : i < xs.length) :
    let a := v + BitVec.ofNat 64 i
    a.toNat = v.toNat + i ∧ inside b.input a 1 ∧ b.input.Contains a ∧ m a.toNat = xs[i] := by
  have last := h.last
  have low := h.lower
  have addr : (v + BitVec.ofNat 64 i).toNat = v.toNat + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨addr,?_,?_,?_⟩
  · unfold inside
    simp only [Buffers.input,addr]
    omega
  · simp only [Region.Contains,Buffers.input,addr]
    omega
  · rw [addr,h.byteAt i hi]

end Quic.OnClientHello.Registered
