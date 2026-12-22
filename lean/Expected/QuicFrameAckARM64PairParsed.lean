import Expected.QuicFrameAckARM64Advance
import Expected.QuicFrameAckARM64PairRead

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {a : Invocation os}

def extraParsedLog (a : Invocation os) (rest : Children Arm64.State) (cur : Address) (wire : Wire) :=
  extraReadLog a rest cur wire ++
    ((match V2.reference wire with
      | .error _ => extraEmptyLog os a.b
      | .ok _ => extraAdvanceLog os a.b) ++ extraPointerLog os a.b).map Observation.step

end Quic.FrameAck.ARM64
