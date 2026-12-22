import Expected.QuicFrameAckARM64WriteDelay

namespace Quic.FrameAck.ARM64

open Arm64
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

variable {os : OS} {a : Invocation os}

def scaledLog (a : Invocation os) (x : Packet) (delay : Nat) (rest : Children Arm64.State) :
    List (Observation (decoderChildren a (spaceChildren a rest)).Log) :=
  testedLog a x rest ++ ((readDelayLog os a.b).map Observation.step ++
    ((arithmeticLog a.b).map Observation.step ++
      (writeDelayLog a.b).map Observation.step))

end Quic.FrameAck.ARM64
