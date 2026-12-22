import Expected.QuicFrameAckARM64Empty
import Expected.QuicFrameAckARM64PairRun

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {a : Invocation os}

def extraReadLog (a : Invocation os) (rest : Children Arm64.State) (cur : Address) (wire : Wire) :
    List (Observation (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a rest)))).Log) :=
  (extraGuardLog os a.b).map Observation.step ++
    if wire.length = 0 then [] else
      (extraStageLog os a.b cur wire).map Observation.step ++
        ([.step (callEvent a.b .extra),
          .nested .pair (.inr (.inr (.inr (.inl (pairLog os.profile a.b wire)))))] ++
         (extraStatusLog os a.b).map Observation.step)

end Quic.FrameAck.ARM64
