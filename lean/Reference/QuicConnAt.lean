import Init

namespace Quic.ConnAt

/-- Pinned asm-quic 23d999a: docs/reference/node.md, include/state.inc
    (`ST_CONN_OFF`, `ST_FIXED`, `C_SIZE`) and `quic_layout` in
    asm/core/*/node.s. Each connection occupies one 2520-byte slot. -/
def stride : Nat := 2520

def tableOffset : Nat := 1480

def slotOffset (table index : Nat) : Nat := table + index * stride

/-- Location of the read-only connection-table offset in the state header. -/
def metadataOffset : Nat := 912

structure Layout (table index : BitVec 64) where
  stateBase : BitVec 64
  stateSize : Nat
  connectionCount : Nat
  streamOffset : Nat
  stateAligned : stateBase.toNat % 8 = 0
  connectionsPositive : 0 < connectionCount
  connectionsBounded : connectionCount < 65536
  indexInTable : index.toNat < connectionCount
  tablePosition : table.toNat = tableOffset
  tableExtent : table.toNat + connectionCount * stride = streamOffset
  streamInState : streamOffset ≤ stateSize
  stateExtent : stateBase.toNat + stateSize ≤ 2 ^ 64

def result (table index : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (slotOffset table.toNat index.toNat)

end Quic.ConnAt
