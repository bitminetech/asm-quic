import Reference.QuicStreamAt

namespace Quic.StreamIndex

/-- The pinned asm-quic layout identifies each slot by its state-relative
    offset. A valid slot is one produced by the stream-at specification. -/
structure Layout (table slot : BitVec 64) where
  index : BitVec 64
  stream : Quic.StreamAt.Layout table index
  slotPosition : slot = Quic.StreamAt.result table index

def result (table slot : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 ((slot.toNat - table.toNat) / Quic.StreamAt.stride)

end Quic.StreamIndex
