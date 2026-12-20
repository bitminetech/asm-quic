import Proofs.QuicAppFramesIndex
import Proofs.QuicStreamFreeRelease

namespace Quic.AppFrames.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.StreamFree.Registered (subvalid submem subinside readsImage)

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p}

theorem indexLink (g : Geometry p b) (linked : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (bound : Resolved l calls)
    {read : Address → BitVec 8} {exec : Address → Nat → Prop}
    (text : readsImage read b.entry (fetchImage p))
    (permission : ∀ v n, inside (b.code p) v n → exec v n) :
    StreamAt.Registered.LinkedCall p (calls (indexSite p)) read exec
      (indexOutput p b) (b.fp p) := by
  have dest : (callSite (indexSite p)).entry = StreamAt.Registered.linkedEntry p := by cases p <;> rfl
  have pc : (callSite (indexSite p)).edge.site = StreamAt.Registered.linkedEntry p +
      BitVec.ofNat 64 (lookupEdge p).offset := by cases p <;> rfl
  obtain ⟨entry,site,_⟩ := bound (indexSite p)
  refine ⟨entry.trans dest,lookupEdge p,List.getElem_mem _,site.trans pc,?_,?_⟩
  · change b.fp p + BitVec.ofNat 64 (indexOffset p + 8) = _
    rw [show (lookupEdge p).stackOffset = indexOffset p + 8 by cases p <;> rfl]
  have span := indexSpan g linked placed bound
  refine ⟨subvalid g.code span,permission _ _ span,?_,?_⟩
  · intro v dst src
    exact g.separateReads (b.stack p) (by simp [Buffers.exclusive]) (b.code p) (by simp) v
      (submem (indexStack g) dst) (submem span src)
  · have coord : (calls (indexSite p)).actualCall = b.entry + BitVec.ofNat 64 (Call.lookup.offset p) :=
      Call.lookup.atCall linked placed bound
    rw [coord]
    exact text.part (lookupWindow p).1 (lookupWindow p).2.2

theorem indexLayout (g : Geometry p b) {x : Slot} (hx : x ∈ b.slots)
    {v w : Address} (tv : v = BitVec.ofNat 64 b.table) (iw : w = BitVec.ofNat 64 x.index.toNat) :
    ∃ layout : StreamAt.Layout v w, layout.stateBase = b.arena ∧
      tablePtr b = layout.stateBase + BitVec.ofNat 64 StreamAt.metadataOffset ∧
      (Region.mk (indexOutput p b) 8).Disjoint ⟨layout.stateBase,layout.stateSize⟩ := by
  subst v w
  obtain ⟨lay,base,size⟩ := g.layout x hx
  exact ⟨lay,base,by rw [base];rfl,by rw [base,size];exact indexArena g⟩

end Quic.AppFrames.Registered
