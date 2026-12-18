import Proofs.QuicOnStreamFrameBinding
import Proofs.QuicOnStreamFramePacked

namespace Quic.OnStreamFrame.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile Load)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapFree.Registered (inside)

variable {p : Profile} {b : Buffers} {v : Address} {n : Nat}

def depth (p : Profile) := SegmentAdd.Registered.writable p

theorem depthRoom (p : Profile) : depth p ≤ PeerStream.Registered.writable p ∧
    depth p < 2^64 ∧ p.stack ≤ depth p := by
  cases p <;> decide +kernel

theorem Geometry.childBelow (g : Geometry p b) : depth p ≤ (b.childSP p).toNat := by
  rw [← g.peerStack]
  exact Nat.le_trans (depthRoom p).1 (childRoom g)

theorem Geometry.segmentNat (g : Geometry p b) :
    ((b.segment p).stackBase p).toNat = (b.childSP p).toNat - depth p := by
  have := (depthRoom p).2.1
  have := g.childBelow
  change (b.childSP p - BitVec.ofNat 64 (depth p)).toNat = _
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,BitVec.toNat_ofNat]; omega),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (depthRoom p).2.1]

theorem Geometry.segmentRead (g : Geometry p b) :
    inside (b.stack p) ((b.segment p).stackBase p) (depth p + p.stack) := by
  have := (depthRoom p).1
  have := g.below
  simp only [inside,Buffers.stack,g.stack_nat,g.segmentNat,g.child_nat,g.fp_nat]
  unfold writable at *
  omega

theorem Geometry.segmentWrite (g : Geometry p b) :
    inside (b.peer.scratch p) ((b.segment p).stackBase p) (depth p) := by
  have := (depthRoom p).1
  have := g.below
  simp only [inside,PeerStream.Registered.Buffers.scratch,g.stackEq,g.stack_nat,
    g.segmentNat,g.child_nat,g.fp_nat]
  unfold writable at *
  omega


theorem segmentInside (g : Geometry p b) : (b.code p).Contains (b.segmentResume p) := by
  unfold Buffers.segmentResume
  apply g.site
  change _ < (fetchImage p).length
  cases p <;> decide +kernel


theorem segmentImage {r : Region} (h : r ∈ (b.segment p).images p) : r ∈ b.images p := by
  simp only [SegmentAdd.Registered.Buffers.images,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> simp [Buffers.images]

theorem segmentBelow (g : Geometry p b) (v : Address)
    (hv : ((b.segment p).stack p).Contains v) : v.toNat < (b.fp p).toNat := by
  have top : v.toNat < ((b.segment p).stackBase p).toNat + (depth p + p.stack) := hv.2
  rw [g.segmentNat,g.child_nat] at top
  have := (depthRoom p).2.2
  have more := g.childBelow
  rw [g.child_nat] at more
  have pos := g.below
  rw [g.fp_nat] at *
  unfold writable at pos
  omega

theorem segmentGeometry (g : Geometry p b) :
    SegmentAdd.Registered.Geometry p (b.segment p) := by
  have stk := g.segmentRead
  have out := g.answerWords.1
  have code : b.code p ∈ b.images p := List.mem_cons_self
  have separate := (List.pairwise_cons.mp g.images_apart).1
  have ret := segmentInside g
  have inp := (argsArea g).1
  have put : ∀ r ∈ (b.segment p).images p, r ∈ b.images p := fun _ h => segmentImage h
  refine ⟨(argsArea g).2.2,g.dataAlign,g.outputAlign,g.stateAlign,g.child_aligned,g.childBelow,
    ?_,?_,?_,?_,?_⟩
  · intro r hr
    simp only [SegmentAdd.Registered.Buffers.regions,List.mem_cons] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|h
    · exact subvalid g.stack inp
    · exact g.source
    · exact g.state
    · exact subvalid g.answer out
    · exact subvalid g.stack stk
    · exact g.executable (put _ h)
  · simp only [SegmentAdd.Registered.Buffers.regions,List.pairwise_cons]
    refine ⟨?_,?_,?_,?_⟩
    · intro r hr x hx hy
      simp only [List.mem_cons] at hr
      rcases hr with rfl|rfl|h
      · exact g.stateApart (by simp) x hx (submem out hy)
      · exact g.stateApart (by simp) x hx (submem stk hy)
      · exact g.stateApart (by simp [put r h]) x hx hy
    · intro r hr x hx hy
      rcases List.mem_cons.mp hr with rfl|h
      · exact g.answerApart (by simp) x (submem out hx) (submem stk hy)
      · exact g.answerApart (by simp [put r h]) x (submem out hx) hy
    · exact fun r h x hx hy => g.stackApart (put r h) x (submem stk hx) hy
    · apply List.Pairwise.cons
      · intro r hr
        have heq := List.mem_singleton.mp hr
        subst r
        exact (List.pairwise_cons.mp (List.pairwise_cons.mp g.images_apart).2).1 _ (by simp)
      · exact List.Pairwise.cons (by simp) List.Pairwise.nil
  · intro r hr x hx hy
    have live : (b.stack p).Contains x := submem inp hx
    simp only [SegmentAdd.Registered.Buffers.regions,List.mem_cons] at hr
    rcases hr with rfl|rfl|rfl|h
    · exact g.stateApart (by simp) x hy live
    · exact g.answerApart (by simp) x (submem out hy) live
    · exact Nat.not_le_of_lt (segmentBelow g x hy) (Nat.le_trans (argsArea g).2.1 hx.1)
    · exact g.stackApart (put r h) x live hy
  · intro r hr x hx hy
    simp only [SegmentAdd.Registered.Buffers.regions,List.mem_cons] at hr
    rcases hr with rfl|rfl|rfl|h
    · exact g.separated _ (by simp) x hx (show b.arena.Contains x from hy)
    · exact g.separated _ (by simp) x hx (submem out hy)
    · exact g.separated _ (by simp) x hx (submem stk hy)
    · exact g.separated _ (by simp [put r h]) x hx hy
  · intro r hr h
    simp only [SegmentAdd.Registered.Buffers.regions,List.mem_cons] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|live
    · exact g.stackApart code _ (submem inp h) ret
    · exact g.separated _ (by simp [code]) _ h ret
    · exact g.stateApart (by simp [code]) _ h ret
    · exact g.answerApart (by simp [code]) _ (submem out h) ret
    · exact g.stackApart code _ (submem stk h) ret
    · simp only [SegmentAdd.Registered.Buffers.images,List.mem_cons,List.not_mem_nil,or_false] at live
      rcases live with rfl|rfl <;> exact separate _ (by simp) _ ret h

end Quic.OnStreamFrame.Registered
