import Proofs.QuicStreamAckedMoveData

namespace Quic.StreamAcked.Registered

open Quic.HeapAlloc (Bytes Heap readLE)
open Quic.StreamAdvance
open Quic.StreamDropRx (viewHeap view_read viewSlot viewAfter)
open Quic.RangesRemove (count)
open Quic.RangesAdd (Interval readWord)

variable {p : Buffers} {s : Nat} {m u t : Bytes} {h : Heap m p.extent} {ps rs : List Nat}

variable {orig : Bytes} {a : Input orig p} {c : StreamAdvance.Registered.Buffers}

structure ChildInput {orig : Bytes} {p : Buffers} (a : Input orig p)
    {m : Bytes} {c : StreamAdvance.Registered.Buffers}
    (input : StreamAdvance.Registered.Input m c) : Prop extends Transfer a m c where
  offsets : input.offsets = a.offsets
  start : input.heap.start = a.heap.start
  top : input.heap.top = a.heap.top
  blocks : input.heap.blocks = a.heap.blocks
  lists : input.heap.freeList = a.heap.freeList

theorem Transfer.input (x : Transfer a m c) :
    ∃ i : StreamAdvance.Registered.Input m c, ChildInput a i := by
  obtain ⟨i,ps,lo,hi,bs,ls⟩ := x.data
  exact ⟨i,x,ps,lo,hi,bs,ls⟩

namespace ChildInput
variable {i : StreamAdvance.Registered.Input m c} (x : ChildInput a i)
include x

theorem field (d : Nat) (lo : 56 ≤ d) (hi : d+8 ≤ 112) :
    readLE (stateBytes m p) ((request orig p).stream+d) 8 =
      readLE (stateBytes orig p) ((request orig p).stream+d) 8 := by
  rw [x.view.le (by have := a.slot_fit;omega : (request orig p).stream+d+8 ≤ p.extent)]
  apply StreamDropRx.readLE_agree
  intro j hj
  exact a.stage.writes _ (by omega) (by omega) (by omega)

theorem sizes :
    a.offsets.map (chunkSize (stateBytes m p)) = a.offsets.map (chunkSize (stateBytes orig p)) := by
  rw [x.view.sizes (chunks_fit (p := p) a.queue)]
  apply List.map_congr_left
  intro off mem
  exact a.stage.writes.edit.payload a.queue.slot (a.queue.chain.allocated off mem) 8

theorem marker :
    finSeen (request orig p).stream (stateBytes m p) =
      if (request orig p).fin = 0 then finSeen (request orig p).stream (stateBytes orig p)
      else true := by
  refine Eq.trans ?_ a.stage_public.2
  unfold finSeen
  rw [x.view.word (by have := a.slot_fit;unfold ranges;omega :
    ranges (request orig p).stream+8 ≤ p.extent)]

set_option maxHeartbeats 1100000 in
theorem key :
    StreamAdvance.Registered.publicKey i = (publicKey a).advance c := by
  have front := congrArg Prod.fst a.stage_public.1
  have entries := congrArg Prod.snd a.stage_public.1
  dsimp only at front entries
  have cap := a.stage.cap
  rw [size_pending] at cap
  unfold StreamAdvance.Registered.publicKey Public.advance publicKey
  dsimp only
  rw [x.start,x.top,x.blocks,x.lists,x.same,x.offset,x.offsets,x.sizes,x.marker,
      x.view.front a.slot_fit,x.view.samePending (by have := a.slot_fit;omega) cap,
      front,entries]
  unfold baseField writtenField
  rw [x.field 88 (by decide) (by decide),x.field 96 (by decide) (by decide)]

end ChildInput
end Quic.StreamAcked.Registered
