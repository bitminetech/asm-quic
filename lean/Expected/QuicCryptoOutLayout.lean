import Reference.QuicCryptoOut

namespace Quic.CryptoOut
open Quic.HeapAlloc (Heap Block Bytes readLE headerBytes blockBytes fixedBytes)

/-- State-relative coordinates of a live slot and a transcript. These
requirements are independent of both capacity tests. -/
structure Layout {mem : Bytes} {extent : Nat} (h : Heap mem extent) (q : Request) : Prop where
  slotAligned : q.slot % 8 = 0
  transcriptAligned : q.transcript % 8 = 0
  afterHeader : fixedBytes ≤ q.slot
  beforeHeap : q.slot + 24 ≤ h.start
  transcript : ∃ t ∈ h.blocks, t.free = false ∧
    q.transcript = h.start + t.offset + headerBytes + 720 ∧
    headerBytes + 720 + 8 + TlsAppend.capacity ≤ blockBytes t.order
  existing : readLE mem q.slot 8 ≠ 0 →
    ∃ s ∈ h.blocks, s.free = false ∧
      readLE mem q.slot 8 = h.start + s.offset + headerBytes ∧
      headerBytes + room ≤ blockBytes s.order ∧
      (readLE mem q.slot 8 + room ≤ q.transcript ∨
        q.transcript + 8 + TlsAppend.capacity ≤ readLE mem q.slot 8)

end Quic.CryptoOut
