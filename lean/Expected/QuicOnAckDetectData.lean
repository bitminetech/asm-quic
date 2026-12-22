import Expected.QuicDetectLossStorage
import Expected.QuicOnAckDetectLink
import Expected.QuicOnAckGoneNode

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.DetectLoss.Registered (Ring Snapshot Handler Progress Input)
structure DetectData (p : Profile) (b : Buffers) (x : DetectLoss.Expected.Input)
    (r : Ring) (m : Bytes) where
  snapshot : Snapshot b.extent b.conn r m x
  heap : x.occupied ≠ [] →
    let heap := HeapAlloc.readLE m HeapAlloc.heapOffsetField 8
    heap ≤ r.base ∧ (0 < r.historyCapacity → heap ≤ r.historyBase)
  handler : ∀ {i u slot}, Progress b.extent b.conn x m i u →
    x.occupied[i]? = some slot → DetectLoss.retireSlot x slot = true →
      Handler (detectBuffers p b) b.conn slot u

def DetectInput (p : Profile) (b : Buffers) (x : DetectLoss.Expected.Input)
    (r : Ring) (m : Bytes) :=
  ∀ u, RecordGone.Same b.extent u (arenaBytes b m) → DetectData p b x r u

variable {p : Profile} {b : Buffers} {m t : Bytes} {slots : List (Nat × Address)} {v : Address}
  {x : DetectLoss.Expected.Input} {r : Ring}

end Quic.OnAck.Registered
