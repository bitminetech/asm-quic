import Expected.QuicFrameAckARM64ThroughLimit
import Expected.QuicFrameAckRows

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def seedLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+308,4,[]⟩,
   ⟨b.entry+312,4,[(.write,workAt b 128,16)]⟩,
   ⟨b.entry+316,4,[]⟩]

end Quic.FrameAck.ARM64
