import Expected.QuicFrameAckRangesEnd
import Expected.QuicFrameAckX86ThroughWidth

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {a : Invocation os}

def rangePlan (a : Invocation os) (x : Packet) (rest : Children Cpu) :
    RangePlan (Observation (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a rest)))).Log) where
  test := (loopGateLog os a.b).map Observation.step
  gap := gapLog a x rest
  width i prior gap len := (widthLog os a.b i prior gap len).map Observation.step
  fits wire := wire.length ≠ 0 → (pairLog os.profile a.b wire).length ≤ 272

end Quic.FrameAck.X86_64
