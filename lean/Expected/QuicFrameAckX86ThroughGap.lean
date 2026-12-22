import Expected.QuicFrameAckX86RowBack

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {a : Invocation os}

variable {x : Packet} {wire tail : Wire}

def gapLog (a : Invocation os) (x : Packet) (rest : Children Cpu) (wire : Wire) :=
  extraParsedLog a rest (pointer a.b x wire) wire ++
    (match V2.reference wire with
      | .error _ => []
      | .ok _ => (gapGuardLog os a.b).map Observation.step)

end Quic.FrameAck.X86_64
