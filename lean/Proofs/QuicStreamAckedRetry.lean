import Proofs.QuicStreamAckedPreserve

namespace Quic.StreamAcked

open Quic.HeapAlloc (Bytes Heap readLE)
open Quic.StreamAdvance
open Quic.RangesAdd
open Quic.StreamDropRx (readLE_agree read_write_eq)

variable {m u : Bytes} {s : Nat} {xs : List Interval} {r : Interval}

open Quic.StreamAcknowledged
variable {v : Option Interval} {a : Update}

theorem retry_outside (m : Bytes) (s : Nat) (v : Option Interval)
    (i : Nat) (outside : i < s+128 ∨ s+200 ≤ i) : retry m s v i = m i := by
  cases v with
  | none => rfl
  | some r =>
    let q : StreamLost.Request := ⟨r.start,r.stop,0⟩
    let st := StreamLost.stateAt m s
    let req := StreamLost.lostRange st q
    have clean : StreamLost.mark m s st q = m := by
      simp [StreamLost.mark,StreamLost.retryFin,q]
    change StreamLost.update m s st q i = m i
    unfold StreamLost.update
    rw [clean]
    split
    · have sound := plan_sound (active m (s+128)) req
      cases eq : plan (active m (s+128)) req with
      | mk status choice =>
        rw [eq] at sound
        cases choice with
        | none => rfl
        | some op =>
          have len : (active m (s+128)).length = RangesRemove.count m (s+128) := by
            simp [active]
          rw [len] at sound
          obtain ⟨_,old,_,_,first,new⟩ := sound
          apply splice_preserves_outside op m _ _ 4 _ old new first
          unfold RangesRemove.listSize
          omega
    · rfl

theorem retry_edit (s : Nat) (m : Bytes) (v : Option Interval) :
    Edit s m (retry m s v) := by
  intro i hi
  unfold streamBytes at hi
  exact retry_outside m s v i (by omega)

theorem retry_preserves (s : Nat) (m : Bytes) (v : Option Interval)
    (cap : (pending s m).length ≤ 6) :
    frontier s (retry m s v) = frontier s m ∧ pending s (retry m s v) = pending s m := by
  refine ⟨?_,pending_same (by rw [← size_pending];exact cap) ?_ ?_⟩
  · apply read_same
    unfold frontierField
    intro i _ hi
    exact retry_outside _ _ _ _ (by omega)
  · unfold RangesRemove.count
    rw [retry_outside m s v _ (by unfold ranges;omega)]
  · intro i lo _
    exact retry_outside m s v _ (by omega)

theorem drain_info {f : BitVec 64} {xs : List Interval} {pos : BitVec 64}
    {ys : List Interval} (h : xs.length ≤ 6)
    (left : (pos,ys) = drain f xs) (right : drain f xs = (a.frontier,a.retained)) :
    pos = a.frontier ∧ ys = a.retained ∧ ys.length ≤ 6 := by
  have small := fit (f := f) h
  dsimp only at small
  rw [← left] at small
  exact ⟨(Prod.mk.inj (left.trans right)).1,(Prod.mk.inj (left.trans right)).2,small⟩

set_option maxHeartbeats 450000 in
theorem Prepared.final {n : Nat} {h : Heap m n} {ps retired : List Nat} {t : Bytes}
    (stage : Prepared s m u v a) (q : Queue h s ps)
    (res : StreamAdvance.Result n s u ps retired t) :
    frontier s (StreamAcked.retry t s v) = a.frontier ∧ pending s (StreamAcked.retry t s v) = a.retained ∧
      v.toList = a.retransmit := by
  have cap := stage.cap
  have lim : RangesRemove.count u (ranges s) ≤ 6 := by rw [← size_pending];exact cap
  obtain ⟨ack,entries,small⟩ := drain_info cap (drain_exact lim) stage.logical
  have data := band_data (band_advance (stage.writes.queue q) cap res) small
  have retryOK := retry_preserves s t v (by rw [data.2];exact small)
  rw [retryOK.1,retryOK.2,data.1,data.2]
  exact ⟨ack,entries,stage.retry⟩

end Quic.StreamAcked
