import Expected.QuicStreamAdvanceContract

namespace Quic.StreamAdvance
open Quic.HeapAlloc Quic.HeapFree

structure Outcome {original : Bytes} {n : Nat} (h : Heap original n)
    (stream : Nat) (tx : List Nat) (actual : Bytes) : Prop where
  retired : ∃ released final, released <+: tx ∧ Result n stream original tx released final ∧
    (∀ i < n, actual i = final i) ∧
    ∃ updated : Heap actual n,
      updated.start = h.start ∧ updated.top = h.top ∧
      ∀ off, (∃ b, allocatedBlock updated off = some b) ↔
        off ∉ released ∧ ∃ b, allocatedBlock h off = some b

end Quic.StreamAdvance
