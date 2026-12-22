import Expected.QuicFrameAckARM64Loop
import Expected.QuicFrameAckARM64PairParsed

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def loopGateLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+320,4,[]⟩]

end Quic.FrameAck.ARM64
