import Expected.QuicStreamAckedOutcome
import Proofs.QuicRefAckedResult
import Proofs.QuicRefAckedRetain

namespace Quic.RefAcked.Registered

open Quic.HeapAlloc (Bytes Heap)
open Quic.HeapFree (allocatedBlock)
variable {p : Buffers} {orig m t : Bytes} {q : StreamAcked.Request} {a : Input orig p}
variable {c : StreamAcked.Registered.Buffers}

set_option maxHeartbeats 900000 in
theorem Transfer.outcome (x : Transfer a q m c) {i : StreamAcked.Registered.Input m c}
    (offsets : i.offsets = a.offsets) (start : i.heap.start = a.heap.start)
    (top : i.heap.top = a.heap.top) (blocks : i.heap.blocks = a.heap.blocks)
    (out : StreamAcked.Registered.Outcome i t) : Outcome a t := by
  cases c with
  | mk b s r sp ret n =>
    have eq : n = p.extent := x.extent
    subst n
    obtain ⟨rs,final,pre,res,view,heap,low,high,same⟩ := out.complete
    rw [offsets] at pre
    rw [offsets,x.request] at res
    have queue := a.queue q x.route
    obtain ⟨target,ok,equal⟩ := x.view.result x.fit (a.valid q x.route) queue res
    refine ⟨rs,target,pre,queue.chain.distinct.sublist pre.sublist,?_,
      fun j hj => (view j hj).trans (equal j hj),heap,low.trans start,high.trans top,?_⟩
    · unfold Result
      rw [x.route]
      exact ok
    · intro off
      rw [same]
      unfold allocatedBlock
      rw [blocks,start]

end Quic.RefAcked.Registered
