import Expected.QuicFrameAckDecoderData
import Expected.QuicV3Simulation

namespace Quic.FrameAck.Registered

open Quic.Baseline
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

/-- Selector observations depend only on bytes at the current packet suffix. -/
def tags : Nat → Wire → List Nat
  | 0,_ => []
  | _+1,[] => []
  | k+1,x::xs =>
    let n := 2 ^ (x.toBitVec.toNat / 64)
    n :: tags k ((x::xs).drop n)

namespace TripleSite

end TripleSite
end Quic.FrameAck.Registered
