import Proofs.QuicTPReadSpan

namespace Quic.TPRead.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open EthLib.Networking.Quic (Varint)

def afterID (wire : Wire) := wire.drop (width wire)

def cursorAt (b : Buffers) (wire : Wire) := b.stop - BitVec.ofNat 64 wire.length

theorem Remaining.address {b : Buffers} {m : Bytes} {cur : Address} {wire : Wire}
    (h : Remaining b m cur wire) : cur = cursorAt b wire := by
  have stop : cur + BitVec.ofNat 64 wire.length = b.stop := by
    have eq := h.stop
    apply BitVec.eq_of_toNat_eq
    exact (Quic.Copy.address_toNat cur wire.length (by omega)).trans eq
  rw [cursorAt,← stop,BitVec.add_sub_cancel]

theorem identified {wire tail : Wire} {id : Varint}
    (tag : (Varint.decodeList wire).toOption = some (id,tail)) : afterID wire = tail :=
  (decoded_rest tag).2.2

/-- A sequence of complete unknown fields followed by an arbitrary suffix. -/
inductive Extensions : Wire → Wire → Prop where
  | stop (wire : Wire) : Extensions wire wire
  | skip {wire v xs rest : Wire} {id : Nat}
      (decoded : field wire = some (id,v,xs)) (unknown : 16 < id)
      (tail : Extensions xs rest) : Extensions wire rest

variable {x y xs ys : Wire} {c d : Context}

theorem Extensions.parse_eq (h : Extensions x xs) (c : Context) (q : Pending) :
    parse c (x.length / 2) q x = parse c (xs.length / 2) q xs := by
  induction h with
  | stop => rfl
  | @skip wire v mid rest id decoded unknown tail ih =>
    have le := field_bound decoded
    have fuel : wire.length / 2 = (wire.length / 2 - 1) + 1 := by omega
    rw [fuel]
    cases wire with
    | nil => simp at le
    | cons b bs =>
      rw [parse,decoded]
      simp only [accept,if_pos unknown,bind,pure,Option.bind]
      exact (enough c mid q _ _ (by omega) (by omega)).trans ih

theorem matching_field {id : Nat} {v : Wire} (pub : PublicWire c d x y)
    (step : field x = some (id,v,xs)) :
    ∃ w ys, field y = some (id,w,ys) ∧ PublicWire c d xs ys := by
  cases pub with
  | stop _ l _ => rw [step] at l;contradiction
  | next _ l r _ _ tail =>
    rw [step] at l
    cases l
    exact ⟨_,_,r,tail⟩

end Quic.TPRead.Registered
