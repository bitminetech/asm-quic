import Proofs.QuicRefAckedChildSpace
import Proofs.QuicStreamAckedLossView

namespace Quic.RefAcked.Registered

open Quic.HeapAlloc (Bytes Heap readLE)
open Quic.StreamAdvance
open Quic.StreamDropRx (viewHeap)
open Quic.RangesRemove (count)
open Quic.RangesAdd (active)
open Quic.StreamAcked (Permitted Request reset)
open Quic.StreamAcked.Registered (chunks_fit losses_same)
variable {p : Buffers} {orig m : Bytes} {q : Request} {a : Input orig p}
variable {c : StreamAcked.Registered.Buffers}

structure Transfer (a : Input orig p) (q : Request) (m : Bytes)
    (c : StreamAcked.Registered.Buffers) : Prop where
  extent : c.extent = p.extent
  view : StreamAcked.Registered.View c (StreamAcked.Registered.stateBytes m c) (stateBytes orig p)
  request : StreamAcked.Registered.request m c = q
  route : action (stateBytes orig p) (refOffset orig p).toNat = .stream q

namespace Transfer
variable (x : Transfer a q m c)
include x

theorem fit : q.stream+352 ≤ c.extent := by
  have room : q.stream+352 ≤ a.heap.start := (a.queue q x.route).slot.beforeHeap
  have high := a.heap.containsHeap.2
  rw [x.extent];omega

theorem cap : count (stateBytes orig p) (ranges q.stream) ≤ 6 := by
  rw [← size_pending]
  exact (a.valid q x.route).2.2.1.2.1

theorem losses :
    count (StreamAcked.Registered.stateBytes m c) (q.stream+128) = count (stateBytes orig p) (q.stream+128) ∧
    active (StreamAcked.Registered.stateBytes m c) (q.stream+128) = active (stateBytes orig p) (q.stream+128) :=
  losses_same (a.valid q x.route).2.2.2.2 fun i _ hi => x.view i (by have := x.fit; omega)

theorem valid : Permitted (StreamAcked.Registered.stateBytes m c) q := by
  have f := x.fit
  unfold Permitted
  rw [x.view.front f,x.view.samePending (by omega) x.cap,x.losses.1,x.losses.2]
  exact a.valid q x.route

theorem data :
    ∃ i : StreamAcked.Registered.Input m c, i.offsets = a.offsets ∧ i.heap.start = a.heap.start ∧
      i.heap.top = a.heap.top ∧ i.heap.blocks = a.heap.blocks ∧ i.heap.freeList = a.heap.freeList := by
  have carry (h : Heap (stateBytes orig p) c.extent) (ok : Queue h q.stream a.offsets) :
      ∃ i : StreamAcked.Registered.Input m c, i.offsets = a.offsets ∧ i.heap.start = h.start ∧
        i.heap.top = h.top ∧ i.heap.blocks = h.blocks ∧ i.heap.freeList = h.freeList := by
    refine ⟨⟨viewHeap h x.view,a.offsets,?_,?_⟩,rfl,rfl,rfl,rfl,rfl⟩
    · rw [x.request];exact x.view.queue ok x.fit
    · rw [x.request];exact x.valid
  cases c with
  | mk b s r sp ret n =>
    have eq : n = p.extent := x.extent
    subst n
    exact carry a.heap (a.queue q x.route)

theorem sizes :
    a.offsets.map (chunkSize (StreamAcked.Registered.stateBytes m c)) =
      a.offsets.map (chunkSize (stateBytes orig p)) := by
  apply x.view.sizes
  intro j hj
  rw [x.extent]
  exact chunks_fit (p := {c with extent := p.extent}) (a.queue q x.route) j hj

set_option maxHeartbeats 1000000 in
theorem input :
    ∃ i : StreamAcked.Registered.Input m c, i.offsets = a.offsets ∧
      i.heap.start = a.heap.start ∧ i.heap.top = a.heap.top ∧ i.heap.blocks = a.heap.blocks ∧
      StreamAcked.Registered.publicKey i = streamKey a c q := by
  obtain ⟨i,ps,lo,hi,bs,ls⟩ := x.data
  refine ⟨i,ps,lo,hi,bs,?_⟩
  have f := x.fit
  unfold StreamAcked.Registered.publicKey streamKey
  dsimp only
  rw [x.request,ps,lo,hi,bs,ls,x.sizes,x.losses.2,x.view.front f,x.view.samePending (by omega) x.cap]
  unfold finSeen reset
  rw [x.view.le (by unfold baseField;omega : baseField q.stream+8 ≤ c.extent),
      x.view.le (by unfold writtenField;omega : writtenField q.stream+8 ≤ c.extent),
      x.view.word (by unfold ranges;omega : ranges q.stream+8 ≤ c.extent),
      x.view.word (by unfold flagsField;omega : flagsField q.stream+8 ≤ c.extent)]

end Transfer
end Quic.RefAcked.Registered
