import Proofs.QuicStreamNewWindow

namespace Quic.StreamNew.Registered

open Quic.Baseline
open Quic.StreamFree.Registered (submem subvalid)
open Quic.StreamFree (word)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)

variable {prof : Profile} {p : Buffers} {out slot v : Address} {mem : Bytes}

structure Borrow (prof : Profile) (p : Buffers) (slot out v : Address) : Prop where
  valid : (Region.mk v 8).Valid
  aligned : v.toNat % 8 = 0
  read : inside p.stateRegion v 8 ∨ inside (p.stackRead prof) v 8
  location : inside p.stateRegion v 8 ∨ v = slot
  apart : (Region.mk out 8).Disjoint ⟨v, 8⟩

theorem Geometry.borrow (g : Geometry prof p) (cell : Cell prof p out)
    {d : Nat} (fit : d + 8 ≤ p.extent) (aligned : d % 8 = 0) :
    Borrow prof p slot out (ptr p d) := by
  have st := g.state fit (by decide)
  refine ⟨subvalid g.stateValid st,?_,.inl st,.inl st,
    fun _ dst src => g.output_state cell.read _ dst (submem st src)⟩
  rw [g.address fit (by decide)]
  have := g.aligned.1
  omega

theorem Borrow.stack (x : Cell prof p slot) (apart : (Region.mk out 8).Disjoint ⟨slot,8⟩) :
    Borrow prof p slot out slot :=
  ⟨x.fit,x.aligned,.inr x.read,.inr rfl,apart⟩

theorem Geometry.leaf_valid (g : Geometry prof p) (k : Part) {n : Nat}
    (len : (k.region prof p).size = n) : (Region.mk (k.region prof p).base n).Valid := by
  rw [← len]
  exact g.codeValid _ (k.member _ _)


theorem Geometry.pairApart (g : Geometry prof p) :
    (Region.mk (outCell prof p) 8).Disjoint ⟨inCell prof p,8⟩ :=
  fun z hx hy => ordered (Nat.le_of_eq g.order.2) z hy hx

def Resources.connLayout (a : Resources mem p) (g : Geometry prof p) :
    ConnIndex.Layout (word ConnAt.tableOffset) (word a.layout.base.conn) :=
  ⟨word a.layout.owner, (a.arena g).connection, (a.arena g).connection_result.symm⟩

def Resources.streamLayout (a : Resources mem p) (g : Geometry prof p)
    {i : Nat} (valid : i < a.layout.count) :
    StreamIndex.Layout (word a.layout.base.table) (word (a.layout.base.slot i)) :=
  ⟨word i, (a.arena g).lookup valid, ((a.arena g).lookup_result valid).symm⟩

theorem Resources.ownerIndex (a : Resources mem p) (g : Geometry prof p) :
    ConnIndex.result (word ConnAt.tableOffset) (word a.layout.base.conn) = word a.layout.owner :=
  ConnIndex.inverse (a.connLayout g)

theorem Resources.streamIndex (a : Resources mem p) (g : Geometry prof p)
    {i : Nat} (valid : i < a.layout.count) :
    StreamIndex.result (word a.layout.base.table) (word (a.layout.base.slot i)) = word i :=
  StreamIndex.inverse (a.streamLayout g valid)

end Quic.StreamNew.Registered
