import Expected.QuicOnAckDecisionReference

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt)
def pair (b : Buffers) (i : Nat) := b.ranges + BitVec.ofNat 64 (16*i)

structure PairData (b : Buffers) (m : Bytes) (i : Nat) (row : Range) : Prop where
  fit : 16*i+16 ≤ b.rangeExtent
  low : (wordAt m (pair b i)).toNat = row.smallest
  high : (wordAt m (pair b i+8)).toNat = row.largest

/-- The count is carried by the request. Each endpoint is decoded from the
same immutable array for the persistent-history and sent-record searches. -/
inductive Ranges (b : Buffers) (q : Request) (m : Bytes) : Nat → List Range → Prop
  | nil {i} (endIndex : i = q.count.toNat) : Ranges b q m i []
  | cons {i r rs} (head : PairData b m i r) (rest : Ranges b q m (i+1) rs) :
      Ranges b q m i (r::rs)

namespace PairData
end PairData

end Quic.OnAck.Registered
