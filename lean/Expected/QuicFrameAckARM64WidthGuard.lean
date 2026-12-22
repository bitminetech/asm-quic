import Expected.QuicFrameAckARM64GapGuard

namespace Quic.FrameAck.ARM64
open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def widthGuardLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+452,4,[]⟩,
   ⟨b.entry+456,4,[]⟩,
   ⟨b.entry+460,4,[]⟩]

end Quic.FrameAck.ARM64
