import Expected.QuicFrameAckARM64Arithmetic
import Expected.QuicFrameAckARM64ThroughSent

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def readDelayLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+144,4,[(.read,workAt b 80,8)]⟩,
   ⟨b.entry+148,4,[(.read,workAt b 72,8)]⟩,
   ⟨b.entry+152,4,[(.read,b.connection+2088,8)]⟩]

end Quic.FrameAck.ARM64
