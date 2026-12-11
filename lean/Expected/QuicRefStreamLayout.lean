import Reference.QuicRefStream
import Proofs.Baseline

namespace Quic.RefStream

open Quic.Baseline

/-- Only placement information is constrained here. The frame reference's
    index and generation and the slots' used and generation fields are arbitrary. -/
structure Layout (base refOffset table count : Address) where
  stateSize : Nat
  connectionCount : Nat
  heapOffset : Nat
  baseAligned : base.toNat % 8 = 0
  connectionsPositive : 0 < connectionCount
  connectionsBounded : connectionCount < 65536
  countBounded : count.toNat ≤ 1048576
  tablePosition : table.toNat = StreamAt.tableOffset connectionCount
  tableExtent : table.toNat + count.toNat * StreamAt.stride ≤ heapOffset
  heapInState : heapOffset ≤ stateSize
  refAligned : refOffset.toNat % 8 = 0
  refInState : refOffset.toNat + refSize ≤ stateSize
  stateExtent : base.toNat + stateSize ≤ 2 ^ 64

def selected (table : Address) (index : BitVec 32) : Address :=
  StreamAt.result table (index.setWidth 64)

/-- Public path observations use the result of the index bound, followed by
    the outcomes of the live and generation comparisons when executed. -/
inductive Path where
  | outOfTable | unused | stale | live
  deriving DecidableEq

def path (count : Address) (index used : BitVec 32) (generation refGeneration : BitVec 16) :
    Path :=
  if index.toNat < count.toNat then
    if used = 0 then .unused else
      if generation = refGeneration then .live else .stale
  else .outOfTable

end Quic.RefStream
