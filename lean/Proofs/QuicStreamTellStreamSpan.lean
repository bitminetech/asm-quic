import Proofs.QuicStreamTellStreamStack

namespace Quic.StreamTell.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamFree.Registered (submem subvalid subinside)

variable {p : Profile} {b : Buffers} {v out : Address} {n : Nat}

def SpanApart (x : Address) (n : Nat) (y : Address) (w : Nat) :=
  ∀ i, i < n → ∀ j, j < w → x + BitVec.ofNat 64 i ≠ y + BitVec.ofNat 64 j

theorem Geometry.apartHandle (g : Geometry p b) (ok : (Region.mk v n).Valid)
    (off : ∀ x, (Region.mk v n).Contains x → ¬ (b.scratch p).Contains x) :
    SpanApart v n (handleFrame p b) 32 := by
  intro i hi j hj eq
  have a := offset_in ok (a := v) (w := n) (by simp [HeapAlloc.Registered.inside]) hi
  apply off _ a
  rw [eq]
  exact offset_in g.scratch g.handleScratch (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _))

theorem Geometry.stateHandle (g : Geometry p b) (hit : inside b.state v n) :
    SpanApart v n (handleFrame p b) 32 :=
  g.apartHandle (subvalid g.state hit) fun x hx hs =>
    (List.pairwise_cons.mp g.apart).1 _ (by simp) x (submem hit hx) (submem (Geometry.scratchStack p b) hs)

theorem Geometry.apartRecord (g : Geometry p b) (ok : (Region.mk v n).Valid)
    (off : ∀ x, (Region.mk v n).Contains x → ¬ b.list.Contains x) (dst : inside b.list out 8) :
    SpanApart v n out 8 := by
  intro i hi j hj eq
  have a := offset_in ok (a := v) (w := n) (by simp [HeapAlloc.Registered.inside]) hi
  apply off _ a
  rw [eq]
  exact offset_in g.list dst hj

theorem Geometry.recordStack (g : Geometry p b) (dst : inside b.list out 8) :
    (Region.mk out 8).Disjoint ⟨handleFrame p b,32+p.stack⟩ :=
  fun x hx hs => (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _ (by simp) x
    (submem dst hx) (submem (Geometry.scratchStack p b) (submem g.handleScratch hs))

theorem Geometry.handleRecord (g : Geometry p b) (dst : inside b.list out 8) :
    SpanApart (handleFrame p b) (32+p.stack) out 8 :=
  g.apartRecord (subvalid g.scratch g.handleScratch)
    (fun x hx any => (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _ (by simp) x
      any (submem (Geometry.scratchStack p b) (submem g.handleScratch hx))) dst

end Quic.StreamTell.Registered
