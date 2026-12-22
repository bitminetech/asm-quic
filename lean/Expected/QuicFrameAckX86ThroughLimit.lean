import Expected.QuicFrameAckX86FirstLimit

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {a : Invocation os}

def limitedLog (a : Invocation os) (x : Packet) (delay : Nat) (suffix : Wire) (rest : Children Cpu) :=
  throughFirstLog a x delay suffix rest ++ (firstLimitLog os a.b).map Observation.step

end Quic.FrameAck.X86_64
