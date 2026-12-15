import Expected.QuicStreamDropCall

namespace Quic.StreamDrop
open Quic.HeapAlloc Quic.HeapFree

structure Outcome {original : Bytes} {n : Nat} (h : Heap original n)
    (stream : Nat) (tx rx : List Nat) (actual : Bytes) : Prop where
  reference : ∃ final, Result n stream original tx rx final ∧ ∀ i < n, actual i = final i
  ownership : ∃ updated : Heap actual n,
    updated.start = h.start ∧ updated.top = h.top ∧
    ∀ off, (∃ b, allocatedBlock updated off = some b) ↔
      off ∉ retired original stream tx rx ∧ ∃ b, allocatedBlock h off = some b

end Quic.StreamDrop
