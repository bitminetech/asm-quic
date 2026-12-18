import Proofs.QuicSegmentAddSync

namespace Quic.SegmentAdd
open Quic.HeapAlloc Quic.HeapAlloc.Carve
set_option maxHeartbeats 800000

variable {x : Input} {m : Bytes} {pos anchor n i len base want order : Nat}
    {ns : List Nat} {g : Gap} {ms : List Move} {size : Nat} {h : Heap m size}

theorem keepBuffered (pick : select m (blockBytes h.top) g.requested = some (want,order,base))
    (linkOK : Slot h g.link) (live : Live h n len) (width : 8 ≤ len)
    (lo : n+8 ≤ i) (hi : i < n+len) (q : Request) (data : Bytes) :
    g.after q data m i = m i := by
  by_cases same : g.link = n
  · subst n
    have diff := linkOK.fresh pick
    obtain ⟨b,hb,_,eq,fit⟩ := live.keep pick
    obtain ⟨a,ha,_,e,room⟩ := allocated_live pick
    have pair := separate (allocate h pick) hb ha (by rintro rfl;omega)
    unfold Apart at pair
    unfold Gap.after Gap.freshNode
    rw [Gap.frame (by omega) (by omega)]
    exact payloadKept h pick (live.owns (by omega) hi)
  · exact insert_frame pick linkOK live width same (by omega) hi

theorem Walk.buffered (w : Walk x m pos anchor ns ms) (size : x.size ≤ 2^64)
    (c : Cursor x m pos anchor ns) (live : Live c.heap n len)
    (lo : n + 8 ≤ i) (hi : i < n + len) :
    x.output.arena i = m i := by
  induction w with
  | finish done => rw [c.endResult done]
  | covered more le done => rw [c.coveredEnd more le done]
  | skip more le lt _ ih => exact ih (c.advance more le lt) live
  | exhausted ready empty => rw [c.exhausted (ready.pending c) empty]
  | inserted ready success tail ih =>
    obtain ⟨w,o,b,pick⟩ := c.selected success
    have after := ih (c.insert (ready.pending c) size pick) (insert_keep pick c.slot live)
    exact after.trans (keepBuffered pick c.slot live (by omega) lo hi _ _)

theorem Valid.buffered (v : Valid x) (size : x.size ≤ 2^64) (member : n ∈ x.nodes)
    (lo : n + 8 ≤ i) (hi : i < n + 24 + lengthAt x.arena n) :
    i < x.size ∧ x.output.arena i = x.arena i := by
  obtain ⟨ms,plan⟩ := v.plan size
  have c := beginCursor v
  have live := c.room n member
  have fit := live.bounds.2.1
  exact ⟨by omega,Walk.buffered plan size c live lo (by omega)⟩

end Quic.SegmentAdd
