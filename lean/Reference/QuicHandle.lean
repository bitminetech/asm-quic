import Reference.QuicConnIndex
import Reference.QuicStreamIndex

namespace Quic.Handle

/-- The pinned asm-quic tables give handles to connection and stream slots.
    The generation is the full unsigned 32-bit value stored in the slot. -/
inductive Layout (table stride slot : BitVec 64) : Type
  | connection (position : Quic.ConnIndex.Layout table slot)
      (slotStride : stride.toNat = Quic.ConnAt.stride)
  | stream (position : Quic.StreamIndex.Layout table slot)
      (slotStride : stride.toNat = Quic.StreamAt.stride)

/-- The low word identifies the slot and the high word is its generation. -/
def result (table stride slot : BitVec 64) (generation : BitVec 32) : BitVec 64 :=
  BitVec.ofNat 64 ((slot.toNat - table.toNat) / stride.toNat + generation.toNat * 2^32)

end Quic.Handle
