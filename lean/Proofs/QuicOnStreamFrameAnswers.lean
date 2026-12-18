import Proofs.QuicOnStreamFrameReject
import Proofs.QuicSegmentAddSync
import Expected.QuicOnStreamFrameMachine

namespace Quic.OnStreamFrame.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.PeerStream.Registered (Agree)
open Quic.StreamFree.Registered (wordAt)
open Quic.SegmentAdd (Plan Move)

set_option maxHeartbeats 1500000
variable {p : Profile} {b c : Buffers} {m n mem : Bytes} {r : Resources b m} {q : Resources c n}

def Active (r : Resources b m) := accepted (resolved r) (conn r) r.size

def Scheduled (o : Owned r) (ms : List Move) :=
  r.size.stop < StreamRead.streamLimit → Active r → Inserts o → Plan (segmentInput o) ms

theorem schedule (o : Owned r) (g : Geometry p b) : ∃ ms, Scheduled o ms := by
  by_cases hit : r.size.stop < StreamRead.streamLimit ∧ Active r ∧ Inserts o
  · obtain ⟨v,_⟩ := validSegment o hit.2.1.1.1 hit.1 hit.2.2
    have size : b.state.toNat + b.extent ≤ 2^64 := g.state
    obtain ⟨ms,plan⟩ := v.plan (by change b.extent ≤ 2^64; omega)
    exact ⟨ms,fun _ _ _ => plan⟩
  · exact ⟨[],fun a b c => (hit ⟨a,b,c⟩).elim⟩

theorem commonSchedule (o : Owned r) (j : Owned q) (g : Geometry p b) (f : Geometry p c)
    (pub : Public p o j)
    (hit : r.size.stop < StreamRead.streamLimit) (hit' : q.size.stop < StreamRead.streamLimit)
    (a : Active r) (d : Active q) (take : Inserts o) (take' : Inserts j) :
    ∃ ms, Scheduled o ms ∧ Scheduled j ms := by
  obtain ⟨v,s⟩ := validSegment o a.1.1 hit take
  obtain ⟨w,t⟩ := validSegment j d.1.1 hit' take'
  obtain ⟨nodes,intervals,heap⟩ := pub.queues hit a take
  have together : SegmentAdd.Public (segmentInput o) (segmentInput j) :=
    ⟨pub.clip a,nodes,intervals,v,w,
      s.start.trans (heap.start.trans t.start.symm),
      s.top.trans (heap.top.trans t.top.symm),
      s.freeList.trans (heap.lists.trans t.freeList.symm)⟩
  have size : b.state.toNat + b.extent ≤ 2^64 := g.state
  have size' : c.state.toNat + c.extent ≤ 2^64 := f.state
  obtain ⟨ms,pl,pr⟩ := together.common (by change b.extent ≤ 2^64; omega)
    (by change c.extent ≤ 2^64; omega)
  exact ⟨ms,fun _ _ _ => pl,fun _ _ _ => pr⟩

variable (o : Owned r) (small : r.size.stop < StreamRead.streamLimit)
include small

theorem receiveResult : expected o =
    receive b.extent b.dataSize (resolved r) (conn r) r.size o.rx (view m b.data) := by
  rw [expected,reference,if_pos small]; rfl

theorem bypassed (off : ¬ checkSize (resolved r))
    (arena : Agree b.extent (view mem b.state) (resolved r).arena)
    (code : wordAt mem b.output = BitVec.ofNat 64 (resolved r).error)
    (slot : wordAt mem (b.output+8) = selected r) : Published o mem := by
  have bad : ¬ accepted (resolved r) (conn r) r.size := fun yes => off yes.1
  constructor <;> try unfold Outcome
  all_goals rw [receiveResult o small,receive,if_neg bad,transport,if_neg off]
  · exact arena
  · exact code
  · exact slot

theorem declined (valid : checkSize (resolved r)) (bad : creditError r ≠ 0#64)
    (h : CheckedLimits r mem) : Published o mem := by
  have no : (creditResult r).decision ≠ .accepted := mt (creditOK r).mpr bad
  have off : ¬ accepted (resolved r) (conn r) r.size := fun yes => no yes.2
  constructor <;> try unfold Outcome
  all_goals rw [receiveResult o small,receive,if_neg off,transport,if_pos valid]
  · have same := h.arena
    rw [afterLimits,if_neg no] at same
    exact same
  · rw [h.code]
    rw [BitVec.ofNat_toNat]; rfl
  · exact h.offset

theorem acceptedResult (active : Active r) :
    expected o = if (segmentInput o).request.start < (segmentInput o).request.stop then
      ⟨(segmentInput o).output.arena,(segmentInput o).output.error,(resolved r).offset⟩
    else ⟨charged r,0,(resolved r).offset⟩ := by
  unfold Active at active
  rw [receiveResult o small,receive,if_pos active]
  rfl

theorem noData (active : Active r) (empty : r.size.stop ≤ start r) (h : CheckedLimits r mem) :
    Published o mem := by
  have skip : ¬ (segmentInput o).request.start < (segmentInput o).request.stop :=
    Nat.not_lt.mpr empty
  constructor <;> try unfold Outcome
  all_goals rw [acceptedResult o small active,if_neg skip]
  · have same := h.arena
    rw [afterLimits,if_pos (show (creditResult r).decision = .accepted from active.2)] at same
    exact same
  · exact h.code.trans ((creditOK r).mpr active.2)
  · exact h.offset

theorem inserted (active : Active r) (take : Inserts o)
    (state : ∀ i < b.extent, view mem b.state i = (segmentInput o).output.arena i)
    (code : wordAt mem b.output = BitVec.ofNat 64 (segmentInput o).output.error)
    (slot : wordAt mem (b.output+8) = selected r) : Published o mem := by
  constructor <;> try unfold Outcome
  all_goals unfold Inserts at take
  all_goals rw [acceptedResult o small active,if_pos take]
  · exact state
  · exact code
  · exact slot

end Quic.OnStreamFrame.Registered
