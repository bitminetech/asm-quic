import Expected.QuicFrameAckX86EcnPrep

namespace Quic.FrameAck.X86_64

open X86
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000

variable {os : OS} {a : Invocation os}

def ecnCallLog (a : Invocation os) (i : Nat) (wire : Wire) (rest : Children Cpu) :
    List (Observation (decoderChildren a rest).Log) :=
  (ecnPrepLog os a.b).map Observation.step ++
    [.step (callEvent os.profile a.b .ecn),.nested .triple (.inl (decoderTrace a .ecn i wire))]

end Quic.FrameAck.X86_64
