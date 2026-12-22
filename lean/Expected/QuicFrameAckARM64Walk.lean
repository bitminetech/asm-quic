import Expected.QuicFrameAckARM64ThroughWidth
import Expected.QuicFrameAckRangesEnd

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {a : Invocation os}

def rangePlan (a : Invocation os) (x : Packet) (rest : Children Arm64.State) :
    RangePlan (Observation (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a rest)))).Log) where
  test := (loopGateLog os a.b).map Observation.step
  gap := gapLog a x rest
  width i prior gap len := (widthLog os a.b i prior gap len).map Observation.step
  fits wire := wire.length ≠ 0 → (pairLog os.profile a.b wire).length ≤ 240

end Quic.FrameAck.ARM64
