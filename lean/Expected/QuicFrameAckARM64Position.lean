import Expected.QuicFrameAckARM64Truncated

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def positionLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+604,4,[(.read,cell os.profile b 216,8)]⟩,
   ⟨b.entry+608,4,[]⟩,
   ⟨b.entry+612,4,[]⟩]

end Quic.FrameAck.ARM64
