import Expected.QuicFrameAckAccumulator
import Expected.QuicFrameAckX86Seed

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {a : Invocation os}

def loopStartLog (a : Invocation os) (x : Packet) (delay : Nat) (suffix : Wire) (rest : Children Cpu) :=
  limitedLog a x delay suffix rest ++ (seedLog os a.b).map Observation.step

end Quic.FrameAck.X86_64
