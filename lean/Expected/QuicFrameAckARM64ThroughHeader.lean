import Expected.QuicFrameAckARM64DecoderRun
import Expected.QuicFrameAckARM64Invoke

namespace Quic.FrameAck.ARM64

open Arm64
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

variable {os : OS} {a : Invocation os}

def headerLog (a : Invocation os) (x : Packet) (rest : Children Arm64.State) :
    List (Observation (decoderChildren a rest).Log) :=
  (.step (firstEvent a.b) ::
    (initLog os.profile a.b).map Observation.step) ++
    ((setupLog os a.b).map Observation.step ++ [.step (callEvent a.b .header),
      .nested .triple (.inl (decoderTrace a .header x.first x.wire))])

end Quic.FrameAck.ARM64
