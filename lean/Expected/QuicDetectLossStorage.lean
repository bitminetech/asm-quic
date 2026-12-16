import Expected.QuicDetectLossInput

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)

/-- Both allocated buffers lie in the node heap. An empty ring needs
    neither a trailer nor a history allocation for this operation. -/
def Storage {mem : Bytes} {p : Buffers} (h : Input mem p) :=
  h.x.occupied ≠ [] →
    let heap := HeapAlloc.readLE (stateBytes mem p) HeapAlloc.heapOffsetField 8
    heap ≤ h.ring.base ∧ (0 < h.ring.historyCapacity → heap ≤ h.ring.historyBase)

end Quic.DetectLoss.Registered
