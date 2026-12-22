import Expected.QuicFrameAckX86EcnBack

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {a : Invocation os}

def ecnLog (a : Invocation os) (x : Packet) (wire : Wire) (rest : Children Cpu) :
    List (Observation (decoderChildren a rest).Log) :=
  (ecnTestLog os a.b).map Observation.step ++
    if x.ecn then
      ecnCallLog a (packetIndex x wire) wire rest ++
        ((ecnCheck a.b).map Observation.step ++
          match triple wire with
          | none => []
          | some _ => (ecnBackLog os a.b).map Observation.step)
    else []

end Quic.FrameAck.X86_64
