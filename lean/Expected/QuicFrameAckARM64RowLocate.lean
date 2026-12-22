import Expected.QuicFrameAckARM64RowCheck

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def rowLocateLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+476,4,[]⟩]

end Quic.FrameAck.ARM64
