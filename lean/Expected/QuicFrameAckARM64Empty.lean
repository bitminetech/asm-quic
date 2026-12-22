import Expected.QuicFrameAckARM64Tests

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def firstEmptyLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+280,4,[]⟩,
   ⟨b.entry+284,4,[]⟩]

def extraEmptyLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+424,4,[]⟩]

end Quic.FrameAck.ARM64
