import Proofs.QuicStreamFreeSearch
import Proofs.QuicStreamFreeQueues
import Expected.QuicStreamFreeContract

namespace Quic.StreamFree

open Quic.HeapAlloc Quic.HeapFree
open Quic.StreamDropRx (write_other read_write_eq)

variable {l : Layout} {m out : Bytes} {n p i start : Nat} {xs ys : List Nat}

variable {h : Heap m n} {tx rx : List Nat}

theorem scheduled (data : Input l h tx rx) :
    ∃ out, Plan l n h.start .enter m (schedule l n (shape h) tx rx) .returned out ∧
      Result l n m tx rx out ∧ Survives l m out ∧ StreamDrop.Ownership h out (tx ++ rx) := by
  have d := data.directory
  obtain ⟨ws, mid, send, fit, first, k, path, updateEq⟩ :=
    send_plan (start := h.start) d.slot data.send
  have rem := path.receiver (done := StreamDrop.receiveDone m l.stream)
    ⟨d.slot, data.receive, rfl⟩ data.separate
  obtain ⟨rs, last, receive, capacity, second, ownership⟩ :=
    receive_plan (start := h.start) rem.slot rem.chain
  obtain ⟨same, top, live⟩ := path.ownership
  have ready := (d.send h.startWord send).1
  have finishable := (ready.receive (k.startWord.trans same) receive).1
  refine ⟨_, ?_, complete d send fit k same top live receive capacity ownership⟩
  unfold schedule
  rw [updateEq]
  exact .cons (.enter d) (first.append (second.append (unlink_plan finishable)))

open Quic.StreamDropRx (view_read viewHeap)

theorem Survives.view {actual : Bytes} (d : Directory l m h.start) (s : Survives l m out)
    (view : ∀ j < n, actual j = out j) : Survives l m actual := by
  have high : h.start ≤ n := by have := h.containsHeap; omega
  have b := d.bounds
  have root := b.root_fit
  have lim := b.extent
  have fit := d.slot.beforeHeap
  have base := h.containsHeap.1
  unfold StreamDropRx.streamBytes at fit
  unfold fixedBytes at base
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, s.unique, s.removed,
    s.links.rebase ?_ ?_, ?_, ?_⟩
  · exact (view_read view (at_ := 912) (width := 8) (by omega)).trans s.header.connTable
  · exact (view_read view (at_ := 920) (width := 8) (by omega)).trans s.header.connCount
  · exact (view_read view (at_ := 928) (width := 8) (by omega)).trans s.header.streamTable
  · exact (view_read view (at_ := 936) (width := 8) (by omega)).trans s.header.streamCount
  · exact (view_read view (at_ := l.conn + 4) (width := 4)
      (by unfold Layout.root at root; omega)).trans s.header.live
  · exact (view_read view (at_ := l.root) (width := 8) (by omega)).trans s.links.front_eq
  · intro j hj
    have := b.slot_fit (s.links.valid hj)
    exact ⟨view_read view (by omega), view_read view (by omega),
      view_read view (by unfold Layout.next; omega)⟩
  · exact (view_read view (at_ := l.stream) (width := 4) (by omega)).trans s.generation
  · exact (view_read view (at_ := l.stream + 4) (width := 4) (by omega)).trans s.free

theorem outcome {actual : Bytes} (d : Directory l m h.start)
    (result : Result l n m tx rx out) (s : Survives l m out)
    (owned : StreamDrop.Ownership h out (tx ++ rx))
    (view : ∀ j < n, actual j = out j) :
    Registered.Outcome h l tx rx actual := by
  obtain ⟨k, first, top, transfer⟩ := owned
  exact ⟨⟨out, result, view⟩, s.view d view, viewHeap k view, first, top, transfer⟩

end Quic.StreamFree
