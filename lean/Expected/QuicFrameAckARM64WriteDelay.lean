import Expected.QuicFrameAckARM64ReadDelay

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

def writeDelayLog (b : Buffers) : List Event :=
  [⟨b.entry+172,4,[(.write,workAt b 88,8)]⟩]

end Quic.FrameAck.ARM64
