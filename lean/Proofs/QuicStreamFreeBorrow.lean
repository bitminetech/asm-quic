import Proofs.QuicStreamFreeWindow

namespace Quic.StreamFree.Registered

open Quic.Baseline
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

theorem Resources.selected (r : Resources mem p) : r.layout.index < r.layout.streams :=
  (Links.locate r.input.directory.links).2.1

theorem Resources.owner_input (r : Resources mem p) (g : Geometry prof p)
    (cell : Cell prof p out) :
    Borrow prof p slot out (ptr p (r.layout.stream + 8)) := by
  have fit := r.room.stream
  have align : r.layout.stream % 8 = 0 :=
    (r.input.directory.bounds.slot_fit r.selected).2.2
  exact g.borrow cell (by omega) (by omega)

theorem Geometry.leaf_valid (g : Geometry prof p) (k : Part) {n : Nat}
    (len : (k.region prof p).size = n) : (Region.mk (k.region prof p).base n).Valid := by
  rw [← len]
  exact g.codeValid _ (k.member _ _)

end Quic.StreamFree.Registered
