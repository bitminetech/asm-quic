import Reference.QuicStreamResetLocal
import Expected.QuicStreamDropOutcome

namespace Quic.StreamResetLocal
open Quic.HeapAlloc Quic.HeapFree

structure Outcome {m : Bytes} {n : Nat} (h : Heap m n) (stream code : Nat)
    (tx rx : List Nat) (actual : Bytes) : Prop where
  reference : ∃ final, Result n stream code m tx rx final ∧ ∀ i < n, actual i = final i
  ownership : ∃ updatedHeap : Heap actual n,
    updatedHeap.start = h.start ∧ updatedHeap.top = h.top ∧
    ∀ off, (∃ b, allocatedBlock updatedHeap off = some b) ↔
      off ∉ retired m stream tx rx ∧ ∃ b, allocatedBlock h off = some b

end Quic.StreamResetLocal
