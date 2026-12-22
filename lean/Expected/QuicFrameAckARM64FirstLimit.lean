import Expected.QuicFrameAckARM64ThroughFirst

namespace Quic.FrameAck.ARM64
open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def firstLimitLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+292,4,[]⟩,
   ⟨b.entry+296,4,[(.read,workAt b 64,8)]⟩,
   ⟨b.entry+300,4,[]⟩,
   ⟨b.entry+304,4,[]⟩]

end Quic.FrameAck.ARM64
