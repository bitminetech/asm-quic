import Expected.QuicSegmentAddInput

namespace Quic.SegmentAdd
open Quic.HeapAlloc

/-- Only the allocator layout and the ordered positions and lengths in the
receive chain are public. Neither the new bytes nor old payload bytes (nor
unrelated connection state) participate in this comparison. -/
structure HeapMatch {m t : Bytes} {size extent : Nat}
    (a : Heap m size) (b : Heap t extent) : Prop where
  start : a.start = b.start
  top : a.top = b.top
  lists : a.freeList = b.freeList

structure Public (x y : Input) : Prop where
  request : x.request = y.request
  nodes : x.nodes = y.nodes
  intervals : ∀ n ∈ x.nodes, left x.arena n = left y.arena n ∧
    lengthAt x.arena n = lengthAt y.arena n
  allocator : ∃ v : Valid x, ∃ w : Valid y, HeapMatch v.heap w.heap

end Quic.SegmentAdd
