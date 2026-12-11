import Init

namespace Quic.StreamAt

/-- Pinned asm-quic f198451: docs/reference/node.md, include/state.inc
    (`ST_FIXED`, `C_SIZE`, `ST_STREAM_OFF`, `S_SIZE`) and `quic_layout` in
    asm/core/*/node.s. A stream occupies one 352-byte slot. -/
def stride : Nat := 352

def tableOffset (connectionCount : Nat) : Nat := 1480 + connectionCount * 2520

def slotOffset (table index : Nat) : Nat := table + index * stride

/-- The fixed metadata word supplied to the lookup is a read-only projection
    of the enclosing state's stream-table offset. -/
def metadataOffset : Nat := 928

structure Layout (table index : BitVec 64) where
  stateBase : BitVec 64
  stateSize : Nat
  connectionCount : Nat
  streamCount : Nat
  heapOffset : Nat
  stateAligned : stateBase.toNat % 8 = 0
  connectionsPositive : 0 < connectionCount
  connectionsBounded : connectionCount < 65536
  streamsBounded : streamCount ≤ 1048576
  indexInTable : index.toNat < streamCount
  tablePosition : table.toNat = tableOffset connectionCount
  tableExtent : table.toNat + streamCount * stride ≤ heapOffset
  heapInState : heapOffset ≤ stateSize
  stateExtent : stateBase.toNat + stateSize ≤ 2 ^ 64

def result (table index : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (slotOffset table.toNat index.toNat)

end Quic.StreamAt
