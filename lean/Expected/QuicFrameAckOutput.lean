import Expected.QuicFrameAckDecoderResult

namespace Quic.FrameAck.Registered

open Quic.Baseline
def cursor (first : Nat) : Outcome → Address
  | .truncated => 0
  | .frameEncoding n | .protocolViolation n | .ack n _ => BitVec.ofNat 64 (first+n)

def errorCode : Outcome → Address
  | .truncated | .frameEncoding _ => 7
  | .protocolViolation _ => 10
  | .ack _ _ => 0

end Quic.FrameAck.Registered
