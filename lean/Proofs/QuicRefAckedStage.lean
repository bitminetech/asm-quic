import Proofs.QuicRefAckedTransfer
import Proofs.QuicStreamAckedCarry

namespace Quic.StreamAcked.Registered

open Quic.HeapAlloc (Bytes Heap readLE)
open Quic.StreamAdvance
open Quic.RangesRemove (count)
open Quic.RangesAdd (Interval readWord plan wellFormed)

variable {p : Buffers} {s : Nat} {m u t : Bytes} {h : Heap m p.extent} {ps rs : List Nat}
variable {q : Request} {r : Interval}

namespace View

theorem markView (v : View p u m) (fit : q.stream+352 ≤ p.extent) :
    View p (mark u q) (mark m q) := by
  unfold mark
  split
  · exact v
  · dsimp only
    rw [v.word (i := flagsField q.stream) (by unfold flagsField;omega),
      v.word (i := ranges q.stream) (by unfold ranges;omega)]
    exact (v.write _).write _

set_option maxHeartbeats 950000 in
theorem prepareView (v : View p u m) (fit : s+352 ≤ p.extent)
    (wf : wellFormed (pending s m)) (cap : (pending s m).length ≤ 6)
    (valid : r.start ≤ r.stop) :
    View p (prepare u s r).1 (prepare m s r).1 ∧ (prepare u s r).2 = (prepare m s r).2 := by
  have lim : count m (ranges s) ≤ 6 := by rw [← size_pending];exact cap
  have slot : lastSlot u s = lastSlot m s := by
    change (⟨readWord u (s+288),readWord u (s+296)⟩ : Interval) = ⟨readWord m (s+288),readWord m (s+296)⟩
    rw [v.word (i := s+288) (by omega),v.word (i := s+296) (by omega)]
  unfold prepare
  rw [v.samePending (by omega) lim,v.front fit,slot]
  by_cases reject : (plan (pending s m) ⟨r,6⟩).1 = 1
  · rw [if_pos reject,if_pos reject]
    dsimp only
    by_cases touch : r.start ≤ frontier s m
    · simp only [if_pos touch]
      exact ⟨v.write _,trivial⟩
    · simp only [if_neg touch]
      by_cases earlier : r.start < (lastSlot m s).start
      · simp only [if_pos earlier]
        obtain ⟨_,eq,ordered,length⟩ := six_facts (s := s) (m := m) (r := r) rfl wf cap valid reject
        exact ⟨(v.truncated s).add (s := s) (r := r) (by omega) eq ordered length valid,trivial⟩
      · simp only [if_neg earlier]
        exact ⟨v,trivial⟩
  · rw [if_neg reject,if_neg reject]
    exact ⟨v.add (by omega) rfl wf cap valid,rfl⟩

theorem stageView (v : View p u m) (fit : q.stream+352 ≤ p.extent) (ok : Permitted m q) :
    let a := prepare (mark u q) q.stream q.incoming
    let b := prepare (mark m q) q.stream q.incoming
    View p a.1 b.1 ∧ a.2 = b.2 := by
  have cap := ok.2.2.1.2.1
  rw [size_pending] at cap
  have same := (mark_facts q m cap).2.2
  apply (v.markView fit).prepareView fit _ _ (incoming_valid ok)
  · rw [same];exact ok.2.2.1.1
  · rw [same];exact ok.2.2.1.2.1

theorem resetView (v : View p u m) (fit : s+352 ≤ p.extent) :
    reset u s = reset m s := by
  unfold reset
  rw [v.word (i := flagsField s) (by unfold flagsField;omega)]

end View
end Quic.StreamAcked.Registered
