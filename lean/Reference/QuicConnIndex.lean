import Reference.QuicConnAt

namespace Quic.ConnIndex

/-- The pinned asm-quic layout identifies each slot by its state-relative
    offset. A valid slot is one produced by the connection-at specification. -/
structure Layout (table slot : BitVec 64) where
  index : BitVec 64
  connection : Quic.ConnAt.Layout table index
  slotPosition : slot = Quic.ConnAt.result table index

def result (table slot : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 ((slot.toNat - table.toNat) / Quic.ConnAt.stride)

end Quic.ConnIndex
