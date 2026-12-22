import Expected.QuicFrameAckARM64ReturnCases
import Expected.QuicFrameAckARM64Sent

namespace Quic.FrameAck.ARM64

open Arm64
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

variable {os : OS} {a : Invocation os}

def testedLog (a : Invocation os) (x : Packet) (rest : Children Arm64.State) :
    List (Observation (decoderChildren a (spaceChildren a rest)).Log) :=
  selectedLog a x rest ++ (sentLog (selectSpace x.q) os a.b).map Observation.step

def unsentLog (a : Invocation os) (x : Packet) (rest : Children Arm64.State) :
    List (Observation (decoderChildren a (spaceChildren a rest)).Log) :=
  testedLog a x rest ++ (violationLog a.b ++ (positionLog os a.b ++
    (resultLog os a.b ++ restoreLog os.profile a.b))).map Observation.step

end Quic.FrameAck.ARM64
