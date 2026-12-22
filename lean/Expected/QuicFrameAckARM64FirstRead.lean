import Expected.QuicFrameAckARM64Empty
import Expected.QuicFrameAckARM64SingleGrant

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {a : Invocation os}

def firstReadLog (a : Invocation os) (rest : Children Arm64.State) (cur : Address) (wire : Wire) :
    List (Observation (decoderChildren a (spaceChildren a (singleChildren a rest))).Log) :=
  (firstGuardLog os a.b).map Observation.step ++
    if wire.length = 0 then [] else
      (firstStageLog os a.b cur wire).map Observation.step ++
        ([.step (callEvent a.b .first),
          .nested .single (.inr (.inr (.inl (varintLog os.profile a.b wire))))] ++
         (firstStatusLog os a.b).map Observation.step)

end Quic.FrameAck.ARM64
