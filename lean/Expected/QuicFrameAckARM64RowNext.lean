import Expected.QuicFrameAckARM64RowStore

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def rowNextLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+484,4,[]⟩,
   ⟨b.entry+488,4,[]⟩,
   ⟨b.entry+492,4,[]⟩]

end Quic.FrameAck.ARM64
