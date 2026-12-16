import Expected.QuicStreamAckedContract

namespace Quic.StreamAcked.Registered

open Quic.HeapAlloc (Bytes Heap)
open Quic.HeapFree (allocatedBlock)

structure Outcome {orig : Bytes} {p : Buffers} (a : Input orig p) (t : Bytes) : Prop where
  complete : ∃ retired final, retired <+: a.offsets ∧
    StreamAcked.Result p.extent (request orig p) (stateBytes orig p) a.offsets retired final ∧
    (∀ i < p.extent, t i = final i) ∧
    ∃ updated : Heap t p.extent, updated.start = a.heap.start ∧ updated.top = a.heap.top ∧
      ∀ off, (∃ b, allocatedBlock updated off = some b) ↔
        off ∉ retired ∧ ∃ b, allocatedBlock a.heap off = some b

end Quic.StreamAcked.Registered
