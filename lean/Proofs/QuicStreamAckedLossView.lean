import Proofs.QuicStreamAckedLossInfo
import Proofs.QuicStreamAckedRelocate

namespace Quic.StreamAcked.Registered

open Quic.HeapAlloc (Bytes Heap readLE)
open Quic.StreamAdvance
open Quic.StreamDropRx (viewHeap view_read viewSlot viewAfter)
open Quic.RangesRemove (count)
open Quic.RangesAdd (Interval readWord)

variable {p : Buffers} {s : Nat} {m u t : Bytes} {h : Heap m p.extent} {ps rs : List Nat}


open Quic.RangesAdd (active plan Splice)
open Quic.RangesRemove (slotAddress)

variable {r : Interval}

def retransmit (r : Interval) : StreamLost.Request := ⟨r.start,r.stop,0⟩

theorem absolute_state (m : Bytes) (p : Buffers) (s : Nat) :
    StreamLost.stateAt m (p.state.toNat+s) = StreamLost.stateAt (stateBytes m p) s := by
  simp only [StreamLost.stateAt,Nat.add_assoc,absolute_word]

theorem retry_bytes (m : Bytes) (s : Nat) (r : Interval) (v : StreamLost.State) :
    StreamLost.update m s v (retransmit r) =
    if StreamLost.insert v (retransmit r) then
      match (plan (active m (s+128)) (StreamLost.lostRange v (retransmit r))).2 with
      | none => m
      | some op => op.byteAfter m (s+128) (count m (s+128))
    else m := by
  have clean : StreamLost.mark m s v (retransmit r) = m := by
    simp [StreamLost.mark,StreamLost.retryFin,retransmit]
  unfold StreamLost.update
  rw [clean]
  rfl

theorem absolute_retry (m : Bytes) (p : Buffers) (s : Nat) (r : Interval) :
    stateBytes (retry m (p.state.toNat+s) (some r)) p = retry (stateBytes m p) s (some r) := by
  change stateBytes (StreamLost.update m (p.state.toNat+s) (StreamLost.stateAt m (p.state.toNat+s)) (retransmit r)) p =
    StreamLost.update (stateBytes m p) s (StreamLost.stateAt (stateBytes m p) s) (retransmit r)
  rw [retry_bytes,retry_bytes,absolute_state,Nat.add_assoc,absolute_active]
  split
  · cases (plan (active (stateBytes m p) (s+128)) (StreamLost.lostRange (StreamLost.stateAt (stateBytes m p) s) (retransmit r))).2 with
    | none => rfl
    | some op => exact absolute_splice m p op (s+128) (count (stateBytes m p) (s+128))
  · rfl

theorem View.lossSplice (h : View p u m) (fit : s+200 ≤ p.extent) (op : Splice)
    {c : Nat} (small : c ≤ 4) :
    View p (op.byteAfter u (s+128) c) (op.byteAfter m (s+128) c) := by
  intro i hi
  simp only [Splice.byteAfter,slotAddress]
  split
  · rfl
  split
  · exact h _ hi
  split
  · rfl
  split
  · rfl
  split
  · apply h
    split <;> omega
  · exact h _ hi

theorem View.retry (v : View p u m) (fit : s+352 ≤ p.extent) (small : count m (s+128) ≤ 4)
    (r : Interval) : View p (StreamAcked.retry u s (some r)) (StreamAcked.retry m s (some r)) := by
  have state : StreamLost.stateAt u s = StreamLost.stateAt m s := by
    unfold StreamLost.stateAt
    rw [v.word (i := s+48) (by omega),v.word (i := s+112) (by omega),v.word (i := s+200) (by omega)]
  obtain ⟨cnt,eq⟩ := losses_same small (u := u) (fun i _ hi => v i (by omega))
  change View p (StreamLost.update u s (StreamLost.stateAt u s) (retransmit r))
    (StreamLost.update m s (StreamLost.stateAt m s) (retransmit r))
  rw [retry_bytes,retry_bytes,state,cnt,eq]
  split
  · cases (plan (active m (s+128)) (StreamLost.lostRange (StreamLost.stateAt m s) (retransmit r))).2 with
    | none => exact v
    | some op => exact v.lossSplice (by omega : s+200 ≤ p.extent) op small
  · exact v

end Quic.StreamAcked.Registered
