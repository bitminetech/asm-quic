import Proofs.QuicStreamAckedHeld

namespace Quic.StreamAcked.Registered

open Quic.HeapAlloc (Bytes Heap readLE)
open Quic.StreamAdvance
open Quic.StreamDropRx (viewHeap view_read viewSlot viewAfter)
open Quic.RangesRemove (count)
open Quic.RangesAdd (Interval readWord)

variable {p : Buffers} {s : Nat} {m u t : Bytes} {h : Heap m p.extent} {ps rs : List Nat}


open Quic.RangesAdd (active wellFormed)

theorem losses_same (small : count m (s+128) ≤ 4)
    (same : ∀ i, s+128 ≤ i → i < s+200 → u i = m i) :
    count u (s+128) = count m (s+128) ∧ active u (s+128) = active m (s+128) := by
  have eq : count u (s+128) = count m (s+128) := by
    unfold count
    rw [same _ (by omega) (by omega)]
  refine ⟨eq,?_⟩
  unfold active
  rw [eq]
  apply List.map_congr_left
  intro i hi
  have hi := List.mem_range.mp hi
  apply entry_same
  unfold RangesRemove.slotAddress
  intro j lo bound
  apply same <;> omega

structure LossInfo (key : Public) (s : Nat) (u : Bytes) : Prop where
  resetEq : reset u s = key.reset
  front : frontier s u =
    (StreamAcknowledged.acknowledge key.ack key.intervals key.request.incoming).frontier
  fin : finSeen s u = (if key.request.fin = 0 then key.fin else true)
  entries : active u (s+128) = key.losses
  small : count u (s+128) ≤ 4
  ordered : wellFormed (active u (s+128))

variable {orig : Bytes} {a : Input orig p}

set_option maxHeartbeats 900000 in
theorem Input.loss_info (a : Input orig p)
    (out : StreamAdvance.Result p.extent (request orig p).stream (phase orig p).1 a.offsets rs t)
    (view : View p u t) : LossInfo (publicKey a) (request orig p).stream u := by
  let s := (request orig p).stream
  have fit : s+352 ≤ p.extent := a.slot_fit
  have cap := a.stage.cap
  have q := a.stage.writes.queue a.queue
  have band := band_advance q cap out
  have lim : count (phase orig p).1 (ranges s) ≤ 6 := by rw [← size_pending];exact cap
  obtain ⟨ack,_,small⟩ := drain_info cap (drain_exact lim) a.stage.logical
  have data := band_data band small
  have keep : ∀ i, s+128 ≤ i → i < s+200 → u i = stateBytes orig p i := by
    intro i lo hi
    rw [view i (by omega),band i (by omega) (by omega)]
    exact (drain_lower rfl cap i hi (by omega)).trans (a.stage.writes i (by omega) (by omega) (by omega))
  obtain ⟨wf,num⟩ := a.valid.2.2.2
  obtain ⟨cnt,eq⟩ := losses_same num keep
  refine ⟨?_,?_,?_,eq,cnt.symm ▸ num,eq.symm ▸ wf⟩
  · have f := view.word (i := flagsField s) (by unfold flagsField;omega)
    exact (congrArg (fun x : BitVec 64 => x.getLsbD 11) f).trans
      ((advance_reset q cap out).trans (stage_reset _ _))
  · exact (view.word (i := frontierField s) (by unfold frontierField;omega)).trans (data.1.trans ack)
  · have f := view.word (i := ranges s) (by unfold ranges;omega)
    have g := read_same (m := drained s (phase orig p).1) (u := t) (ranges s)
      (by unfold ranges;intro i lo hi;apply band <;> omega)
    exact (congrArg (fun x : BitVec 64 => x.getLsbD 63) (f.trans g)).trans
      ((consumeVisible _ q rfl cap).1.trans a.stage_public.2)

end Quic.StreamAcked.Registered
