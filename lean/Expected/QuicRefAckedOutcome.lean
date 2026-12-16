import Expected.QuicRefAckedContract

namespace Quic.RefAcked.Registered
open Quic.HeapAlloc (Bytes Heap)
open Quic.HeapFree (allocatedBlock)

/-- The release list records precisely which live heap blocks were retired
    by this acknowledgment. Reset and stale references release nothing. -/
structure Outcome {orig : Bytes} {p : Buffers} (a : Input orig p) (t : Bytes) : Prop where
  complete : ∃ retired final, retired <+: a.offsets ∧ retired.Nodup ∧
    Result p.extent (refOffset orig p).toNat (stateBytes orig p) a.offsets retired final ∧
    (∀ i < p.extent, t i = final i) ∧
    ∃ updated : Heap t p.extent, updated.start = a.heap.start ∧ updated.top = a.heap.top ∧
      ∀ off, (∃ b, allocatedBlock updated off = some b) ↔
        off ∉ retired ∧ ∃ b, allocatedBlock a.heap off = some b

end Quic.RefAcked.Registered
