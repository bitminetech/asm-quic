import Expected.QuicFrameAckX86Advance
import Expected.QuicFrameAckX86PairRead

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {a : Invocation os}

def extraParsedLog (a : Invocation os) (rest : Children Cpu) (cur : Address) (wire : Wire) :=
  extraReadLog a rest cur wire ++
    ((match V2.reference wire with
      | .error _ => extraEmptyLog os a.b
      | .ok _ => extraAdvanceLog os a.b) ++ extraPointerLog os a.b).map Observation.step

end Quic.FrameAck.X86_64
