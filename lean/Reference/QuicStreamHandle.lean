import Reference.QuicStreamIndex

namespace Quic.StreamHandle

abbrev Address := BitVec 64

/-- A stream handle consists of the slot index in its low word and the exact
    unsigned generation loaded from the slot in its high word. The layout
    is the stream table and generation field of the pinned internal state. -/
def result (table slot : Address) (generation : BitVec 32) : Address :=
  Quic.StreamIndex.result table slot + BitVec.ofNat 64 (generation.toNat * 2^32)

/-- The call publishes one eight-byte little-endian handle and returns zero. -/
def run (table slot : Address) (generation : BitVec 32) : Address × Address :=
  (0, result table slot generation)

end Quic.StreamHandle
