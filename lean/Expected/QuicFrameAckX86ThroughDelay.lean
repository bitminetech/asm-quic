import Expected.QuicFrameAckX86WriteDelay

namespace Quic.FrameAck.X86_64

open X86
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

variable {os : OS} {a : Invocation os}

def scaledLog (a : Invocation os) (x : Packet) (delay : Nat) (rest : Children Cpu) :
    List (Observation (decoderChildren a (spaceChildren a rest)).Log) :=
  testedLog a x rest ++ ((readDelayLog os a.b).map Observation.step ++
    ((arithmeticLog a.b).map Observation.step ++
      (writeDelayLog a.b).map Observation.step))

end Quic.FrameAck.X86_64
