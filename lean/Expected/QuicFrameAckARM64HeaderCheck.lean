import Expected.QuicFrameAckARM64ThroughHeader

namespace Quic.FrameAck.ARM64

open Arm64
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

def headerCheck (b : Buffers) : List Quic.HeapFree.Registered.Event :=
  [⟨b.entry+84,4,[]⟩]

end Quic.FrameAck.ARM64
