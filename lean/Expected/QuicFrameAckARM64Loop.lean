import Expected.QuicFrameAckARM64Seed
import Expected.QuicFrameAckAccumulator

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {a : Invocation os}

def loopStartLog (a : Invocation os) (x : Packet) (delay : Nat) (suffix : Wire) (rest : Children Arm64.State) :=
  limitedLog a x delay suffix rest ++ (seedLog os a.b).map Observation.step

end Quic.FrameAck.ARM64
