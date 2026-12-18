import Proofs.QuicSegmentAddRoute

namespace Quic.SegmentAdd.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
variable {b : Buffers} {p : Profile} {m : Bytes} {x : Input}

theorem Geometry.images_apart (g : Geometry p b) :
    (b.images p).Pairwise Region.Disjoint :=
  (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
    g.apart).2).2).2

theorem Geometry.separate (g : Geometry p b) : Separate p b := by
  have here : (b.allocCode p).Contains b.alloc := by
    have pos : 0 < allocatorSize p := by cases p <;> decide
    unfold Region.Contains Buffers.allocCode
    dsimp only
    omega
  refine ⟨?_,fun k j _ => by cases k;cases j;rfl,?_,?_⟩
  · intro k within
    cases k
    exact (List.pairwise_cons.mp g.images_apart).1 _ List.mem_cons_self _ within here
  · exact g.returns _ (by simp [Buffers.regions,Buffers.images])
  · intro k eq
    cases k
    exact g.returns (b.allocCode p) (by simp [Buffers.regions,Buffers.images]) (eq ▸ here)

theorem Agrees.fits (a : Agrees b m x) (g : Geometry p b) : x.size ≤ 2^64 := by
  have fit := g.valid b.arena (by simp [Buffers.regions])
  unfold Region.Valid Buffers.arena at fit
  dsimp only at fit
  rw [← a.extent]
  omega

end Quic.SegmentAdd.Registered
