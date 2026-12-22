import Expected.QuicFrameAckX86DecoderRun
import Expected.QuicFrameAckX86Invoke

namespace Quic.FrameAck.X86_64

open X86
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

variable {os : OS} {a : Invocation os}

def headerLog (a : Invocation os) (x : Packet) (rest : Children Cpu) :
    List (Observation (decoderChildren a rest).Log) :=
  (.step (firstEvent a.b) ::
    (initLog os.profile a.b).map Observation.step) ++
    ((setupLog os a.b).map Observation.step ++ [.step (callEvent os.profile a.b .header),
      .nested .triple (.inl (decoderTrace a .header x.first x.wire))])

end Quic.FrameAck.X86_64
