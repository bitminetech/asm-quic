import Proofs.QuicOnAckHeld

namespace Quic.OnAck.Registered
open Quic.HeapAlloc (Bytes Heap)
open Quic.StreamAdvance
open Quic.StreamDropRx (heapAfterRelease releasedSlot)

set_option maxHeartbeats 1400000
set_option maxRecDepth 30000

variable {m u : Bytes} {n i s : Nat} {h : Heap m n} {ps freed : List Nat}

theorem drainEdit (rs : List RangesAdd.Interval)
    (entries : pending s m = rs) (hi : rs.length ≤ 6) :
    Edit s m (consume s m (frontier s m) rs) := by
  induction rs generalizing m with
  | nil => exact fun _ _ => rfl
  | cons r rs ih =>
    by_cases touch : r.start ≤ frontier s m
    · rw [consume,if_pos touch]
      let v := if frontier s m ≤ r.stop then r.stop else frontier s m
      have lim : RangesRemove.count m (ranges s) ≤ 6 := by rw [← size_pending,entries];exact hi
      have step := ih (pop_pending v entries lim) (by simp at hi;omega)
      rw [pop_frontier] at step
      exact (pop_edit v lim).trans step
    rw [consume,if_neg touch]
    exact fun _ _ => rfl

theorem Held.retire (x : Held h ps i) (slot : StreamSlot h s)
    (away : i < s+8 ∨ s+streamBytes ≤ i) (ret : Retire n s m ps freed u) :
    u i = m i := by
  induction ret with
  | empty | partialChunk => rfl
  | @release m p rest retired final _ g owned _ ih =>
    obtain ⟨a,pick⟩ := owned
    have edit := unlink_edit s p m rest
    have still : StreamSlot g s := StreamAcked.slot_transfer (edit.slot slot)
    obtain ⟨next,eq⟩ := ((x.edited edit slot).rebase g).release pick
    exact (ih next (releasedSlot g still pick)).trans (eq.trans (edit i away))

theorem Held.advance (x : Held h ps i) (slot : StreamSlot h s)
    (away : i < s+8 ∨ s+streamBytes ≤ i) (cap : (pending s m).length ≤ 6)
    (res : StreamAdvance.Result n s m ps freed u) : u i = m i := by
  obtain ⟨mid,path,rfl⟩ := res
  have drained : Edit s m (StreamAdvance.drained s m) := drainEdit _ rfl cap
  have step := (x.edited drained slot).retire (drained.slot slot) away path
  exact (finish_edit s mid i away).trans (step.trans (drained i away))

theorem Held.acked {q : StreamAcked.Request} (x : Held h ps i)
    (away : i < q.stream+8 ∨ q.stream+streamBytes ≤ i)
    (queue : Queue h q.stream ps) (valid : StreamAcked.Permitted m q)
    (res : StreamAcked.Result n q m ps freed u) : u i = m i := by
  unfold StreamAcked.Result at res
  split at res
  · rw [res.2]
  obtain ⟨stage,omitted,eq⟩ :
      ∃ stage omitted, StreamAcked.prepare (StreamAcked.mark m q) q.stream q.incoming = (stage,omitted) :=
    ⟨_,_,rfl⟩
  rw [eq] at res
  obtain ⟨advanced,run,rfl,_⟩ := res
  have data := StreamAcked.staging valid eq
  have edit := data.writes.edit
  have step := (x.edited edit queue.slot).advance (edit.slot queue.slot) away data.cap run
  exact (StreamAcked.retry_edit q.stream advanced omitted i away).trans (step.trans (edit i away))

end Quic.OnAck.Registered
