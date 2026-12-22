import Expected.QuicFrameAckARM64BeforeSpace
import Expected.QuicFrameAckARM64HeaderCases
import Expected.QuicFrameAckSpaceChoice

namespace Quic.FrameAck.ARM64

open Arm64
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

variable {os : OS} {a : Invocation os}

def selectedLog (a : Invocation os) (x : Packet) (rest : Children Arm64.State) :
    List (Observation (decoderChildren a (spaceChildren a rest)).Log) :=
  checkedLog a x (spaceChildren a rest) ++
    ((beforeSpaceLog os a.b).map Observation.step ++
      [.step (callEvent a.b .choose),
       .nested .space (.inr (.inl (pnTrace os.profile a.b (selectSpace x.q))))])

end Quic.FrameAck.ARM64
