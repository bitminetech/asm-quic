import Expected.QuicFrameAckWork
import Expected.QuicOnAckRanges

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.StreamFree.Registered (written)
def rowOffset (i : Nat) := 128 + 16*i

/-- The head of the parser accumulator is the last pair written. -/
def rows : List Range → Slots
  | [] => []
  | r::rs => (rowOffset rs.length+8,BitVec.ofNat 64 r.largest) ::
    (rowOffset rs.length,BitVec.ofNat 64 r.smallest) :: rows rs

variable {rs : List Range} {i : Nat} {r : Range}

end Quic.FrameAck.Registered
