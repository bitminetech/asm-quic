import Expected.QuicFrameAckARM64FirstParsed
import Expected.QuicFrameAckARM64ThroughDelay

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {a : Invocation os}

def throughFirstLog (a : Invocation os) (x : Packet) (delay : Nat) (suffix : Wire) (rest : Children Arm64.State) :=
  scaledLog a x delay (singleChildren a rest) ++
    firstParsedLog a rest (a.b.packet + BitVec.ofNat 64 (x.first + (x.wire.length-suffix.length))) suffix

end Quic.FrameAck.ARM64
