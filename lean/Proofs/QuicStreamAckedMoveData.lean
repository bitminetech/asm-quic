import Proofs.QuicStreamAckedVisible
import Expected.QuicStreamAdvanceOutcome

namespace Quic.StreamAcked.Registered

open Quic.HeapAlloc (Bytes Heap readLE)
open Quic.StreamAdvance
open Quic.StreamDropRx (viewHeap view_read viewSlot viewAfter)
open Quic.RangesRemove (count)
open Quic.RangesAdd (Interval readWord)

variable {p : Buffers} {s : Nat} {m u t : Bytes} {h : Heap m p.extent} {ps rs : List Nat}

open Quic.Baseline (Address)

def phase (mem : Bytes) (p : Buffers) :=
  let q := request mem p
  prepare (mark (stateBytes mem p) q) q.stream q.incoming

def Public.advance (a : Public) (c : StreamAdvance.Registered.Buffers) :
    StreamAdvance.Registered.Public :=
  let values := beforeDrain a.ack a.intervals a.request.incoming
  ⟨c,a.request.stream,a.offsets,a.sizes,a.base,a.written,values.1,values.2,
    if a.request.fin = 0 then a.fin else true,a.heapStart,a.heapTop,a.topology,a.lists⟩

variable {orig : Bytes} {a : Input orig p}

private theorem exact_stage {q : Request} {out : Bytes × Option Interval}
    (ok : Permitted m q) (eq : prepare (mark m q) q.stream q.incoming = out) :
    Prepared q.stream m out.1 out.2 (acknowledged m q) := by
  cases out with
  | mk u v => exact staging ok eq

theorem Input.stage (a : Input orig p) :
    Prepared (request orig p).stream (stateBytes orig p) (phase orig p).1 (phase orig p).2
      (acknowledged (stateBytes orig p) (request orig p)) :=
  exact_stage a.valid rfl

theorem Input.stage_public (a : Input orig p) :
    let q := request orig p
    let s := q.stream
    let u := (phase orig p).1
    let m := stateBytes orig p
    (frontier s u,pending s u) = beforeDrain (frontier s m) (pending s m) q.incoming ∧
    finSeen s u = (if q.fin = 0 then finSeen s m else true) := by
  let q := request orig p
  let m := stateBytes orig p
  have ok := a.valid
  have cap := ok.2.2.1.2.1
  rw [size_pending] at cap
  obtain ⟨_,f,xs⟩ := mark_facts q m cap
  exact ⟨public_stage f xs ok.2.2.1.1 ok.2.2.1.2.1 (incoming_valid ok),
    (prepared_marker (mark m q) q.stream q.incoming).trans (set_marker m q)⟩

structure Transfer {orig : Bytes} {p : Buffers} (a : Input orig p)
    (mem : Bytes) (c : StreamAdvance.Registered.Buffers) : Prop where
  state : c.state = p.state
  extent : c.extent = p.extent
  offset : StreamAdvance.Registered.offsetWord mem c = (request orig p).stream
  view : View p (stateBytes mem p) (phase orig p).1

namespace Transfer

variable {c : StreamAdvance.Registered.Buffers} (x : Transfer a m c)
include x

theorem same : StreamAdvance.Registered.stateBytes m c = stateBytes m p := by
  unfold StreamAdvance.Registered.stateBytes stateBytes
  rw [x.state]

theorem cap :
    count (stateBytes m p) (ranges (request orig p).stream) ≤ 6 := by
  have bound := a.stage.cap
  rw [size_pending] at bound
  unfold count at *
  rw [x.view _ (by have := a.slot_fit;unfold ranges;omega)]
  exact bound

def heap : Heap (stateBytes m p) p.extent :=
  viewHeap (a.stage.writes.edit.heap a.heap a.queue.slot) x.view

theorem queue : Queue x.heap (request orig p).stream a.offsets :=
  x.view.queue (a.stage.writes.queue a.queue) a.slot_fit

set_option maxHeartbeats 1000000 in
theorem data : ∃ input : StreamAdvance.Registered.Input m c,
    input.offsets = a.offsets ∧ input.heap.start = a.heap.start ∧
    input.heap.top = a.heap.top ∧ input.heap.blocks = a.heap.blocks ∧
    input.heap.freeList = a.heap.freeList := by
  have existsHeap :
      ∃ h : Heap (StreamAdvance.Registered.stateBytes m c) c.extent,
        Queue h (StreamAdvance.Registered.offsetWord m c) a.offsets ∧
        h.start = a.heap.start ∧ h.top = a.heap.top ∧ h.blocks = a.heap.blocks ∧
        h.freeList = a.heap.freeList := by
    rw [x.same,x.extent,x.offset]
    refine ⟨x.heap,x.queue,?_⟩
    simp only [heap,viewHeap,Edit.heap,and_self]
  obtain ⟨h,q,info⟩ := existsHeap
  refine ⟨⟨h,a.offsets,q,?_⟩,rfl,info⟩
  rw [x.same,x.offset]
  exact x.cap

end Transfer
end Quic.StreamAcked.Registered
