import Reference.QuicRangesAdd

namespace Quic.StreamAcknowledged

open Quic.RangesAdd

/-- Exact acknowledgment state and ranges to schedule through stream loss recovery. -/
structure Update where
  frontier : BitVec 64
  retained : List Interval
  retransmit : List Interval

/-- Consume only consecutive acknowledged intervals touching the frontier. -/
def drain (frontier : BitVec 64) : List Interval → BitVec 64 × List Interval
  | [] => (frontier, [])
  | head :: tail =>
      if head.start ≤ frontier then
        drain (if frontier ≤ head.stop then head.stop else frontier) tail
      else (frontier, head :: tail)

/-- An exact splice may transiently need seven entries. Drain the acknowledged
    prefix, then retain the six earliest pending intervals. The remaining
    interval is eligible for retransmission through the loss range machinery. -/
def acknowledge (frontier : BitVec 64) (pending : List Interval) (incoming : Interval) : Update :=
  let merged := (exactSplice pending incoming).apply pending
  let (frontier, remaining) := drain frontier merged
  ⟨frontier, remaining.take 6, remaining.drop 6⟩

end Quic.StreamAcknowledged
