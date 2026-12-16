import Proofs.QuicStreamAckedLossData
import Expected.QuicStreamAckedOutcome

namespace Quic.StreamAcked.Registered

open Quic.HeapAlloc (Bytes Heap readLE)
open Quic.StreamAdvance
open Quic.StreamDropRx (viewHeap view_read viewSlot viewAfter)
open Quic.RangesRemove (count)
open Quic.RangesAdd (Interval readWord)

variable {p : Buffers} {s : Nat} {m u t : Bytes} {h : Heap m p.extent} {ps rs : List Nat}


open Quic.StreamDropRx (releasedSlot)

variable {orig : Bytes} {a : Input orig p} {r : Interval}

theorem Ownership.transport (o : Ownership a rs m p.extent) (v : View p u m) :
    Ownership a rs u p.extent := by
  obtain ⟨h,lo,hi,eq⟩ := o
  exact ⟨viewHeap h v,lo,hi,eq⟩

theorem Advanced.transport (out : Advanced a m) (v : View p u m) : Advanced a u := by
  obtain ⟨rs,t,pre,res,view,own⟩ := out
  exact ⟨rs,t,pre,res,v.trans view,own.transport v⟩

theorem retire_slot {n : Nat} {g : Heap m n} (ret : Retire n s m ps rs u)
    (a : StreamSlot g s) : ∃ h : Heap u n, StreamSlot h s := by
  induction ret with
  | empty | partialChunk => exact ⟨_,a⟩
  | @release m p rest retired final _ k owned _ ih =>
    obtain ⟨b,pick⟩ := owned
    have slot : StreamSlot k s := slot_transfer ((unlink_edit s p m rest).slot a)
    exact ih (releasedSlot k slot pick)

theorem advance_slot {n : Nat} {g : Heap m n} (a : Queue g s ps)
    (cap : (pending s m).length ≤ 6) (res : StreamAdvance.Result n s m ps rs u) :
    ∃ h : Heap u n, StreamSlot h s := by
  obtain ⟨t,path,rfl⟩ := res
  obtain ⟨_,queue,_⟩ := drain_queue _ a rfl cap
  obtain ⟨h,slot⟩ := retire_slot path queue.slot
  exact ⟨_,(finish_edit s t).slot slot⟩

theorem Ownership.retrying (o : Ownership a rs m p.extent) (v : Option Interval)
    (slot : StreamSlot h s) : Ownership a rs (retry m s v) p.extent := by
  obtain ⟨g,lo,hi,eq⟩ := o
  exact ⟨(retry_edit s m v).heap g (slot_transfer slot),lo,hi,eq⟩

theorem Outcome.transport (o : Outcome a m) (v : View p u m) : Outcome a u := by
  obtain ⟨rs,t,pre,res,view,own⟩ := o.complete
  exact ⟨rs,t,pre,res,v.trans view,Ownership.transport own v⟩

theorem Input.skipped (a : Input orig p)
    (off : reset (stateBytes orig p) (request orig p).stream = true)
    (view : View p u (stateBytes orig p)) : Outcome a u := by
  refine ⟨[],_,by simp,?_,view,viewHeap a.heap view,rfl,rfl,?_⟩
  · simp [StreamAcked.Result,off]
  · intro i
    simp only [List.not_mem_nil,not_false_eq_true,true_and]
    rfl

set_option maxHeartbeats 900000 in
theorem Advanced.outcome {v : Option Interval} (out : Advanced a m)
    (live : reset (stateBytes orig p) (request orig p).stream = false)
    (omitted : (phase orig p).2 = v)
    (same : View p u (retry m (request orig p).stream v)) : Outcome a u := by
  let s := (request orig p).stream
  obtain ⟨rs,t,pre,res,view,own⟩ := out
  obtain ⟨heap,slot⟩ := advance_slot (a.stage.writes.queue a.queue) a.stage.cap res
  have ok : phase orig p = ((phase orig p).1,v) := by rw [← omitted]
  have final := finish_result a.valid live a.queue ok res
  have writes := own.retrying v (viewSlot view slot)
  refine ⟨rs,_,pre,final,?_,writes.transport same⟩
  apply same.trans
  cases v with
  | none => exact view
  | some r => exact view.retry a.slot_fit (a.loss_info res (fun _ _ => rfl)).small r

end Quic.StreamAcked.Registered
