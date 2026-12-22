import Expected.QuicFrameAckARM64WidthGuard

namespace Quic.FrameAck.ARM64
open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def rowCheckLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+464,4,[]⟩,
   ⟨b.entry+468,4,[]⟩,
   ⟨b.entry+472,4,[]⟩]

end Quic.FrameAck.ARM64
