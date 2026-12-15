import Expected.QuicStreamDropOutcome
import Proofs.QuicStreamDropChild
import Proofs.QuicStreamDropLoop
import Proofs.QuicStreamDropRxLoop

namespace Quic.StreamDrop
open Quic.HeapAlloc Quic.HeapFree Registered

variable {m mid actual last : Bytes} {n stream : Nat} {h : Heap m n}
    {k : Heap mid n} {tx rx : List Nat} {ws rs : List Write}

theorem sendOnly (path : Traversal n stream h tx k) (slot : StreamSlot h stream)
    (pending : StreamDropRx.Chain h stream rx) (sep : (tx ++ rx).Nodup)
    (send : ReleaseResult (stream := stream) h tx ws mid)
    (done : receiveDone m stream = false) (view : ∀ i < n, actual i = clear stream mid i) :
    Outcome h stream tx rx actual := by
  refine ⟨⟨_,⟨_,_,send.contents,send.capacity,?_⟩,view⟩,?_⟩
  · simp [done]
  · have live := (path.receiver (done := receiveDone m stream) ⟨slot,pending,rfl⟩ sep).slot
    obtain ⟨start,top,still⟩ := path.ownership
    refine ⟨viewHeap (heapAfterClear k live) view,start,top,?_⟩
    simpa [retired,done] using still

theorem bothQueues (path : Traversal n stream h tx k)
    (send : ReleaseResult (stream := stream) h tx ws mid) (done : receiveDone m stream = true)
    {child : Bytes} {heap : Heap child n}
    (start : heap.start = k.start) (top : heap.top = k.top)
    (same : ∀ p, allocatedBlock heap p = allocatedBlock k p)
    (view : ∀ i < n, child i = clear stream mid i)
    (recv : StreamDropRx.ReleaseResult (stream := stream) heap rx rs last)
    (final : ∀ i < n, actual i = last i) : Outcome h stream tx rx actual := by
  obtain ⟨out,ref,agree⟩ := receive_view view recv.contents
  refine ⟨⟨out,⟨_,_,send.contents,send.capacity,?_⟩,
    fun i hi => (final i hi).trans (agree i hi)⟩,?_⟩
  · rw [if_pos done]
    exact ⟨_,ref,recv.capacity⟩
  · obtain ⟨updated,first,limit,remain⟩ := recv.allocator
    obtain ⟨st,tp,still⟩ := path.ownership
    refine ⟨viewHeap updated final,first.trans (start.trans st),limit.trans (top.trans tp),?_⟩
    intro p
    change (∃ b, allocatedBlock updated p = some b) ↔ _
    rw [remain,same,still]
    simp only [retired,if_pos done,List.mem_append,not_or,and_assoc,and_left_comm]

end Quic.StreamDrop
