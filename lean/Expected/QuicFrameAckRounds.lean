import Expected.QuicFrameAckSegment

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (Event)
/-- Each round consumes one byte from the segment and places it at the
    same offset in the slot. The log does not include the byte's value. -/
def copyLog (step : Nat → List Event) (start : Nat) : Nat → List Event
  | 0 => []
  | n+1 => step start ++ copyLog step (start+1) n

end Quic.FrameAck.Registered
