import Expected.QuicFrameAckARM64Setup
import Expected.QuicFrameAckSpaceChoice

namespace Quic.FrameAck.ARM64
open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

def arithmeticLog (b : Buffers) : List Event :=
  [⟨b.entry+156,4,[]⟩,
   ⟨b.entry+160,4,[]⟩,
   ⟨b.entry+164,4,[]⟩,
   ⟨b.entry+168,4,[]⟩]

end Quic.FrameAck.ARM64
