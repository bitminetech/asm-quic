import Expected.QuicFrameAckARM64Position

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

def successLog (b : Buffers) : List Event :=
  [⟨b.entry+584,4,[]⟩,
   ⟨b.entry+588,4,[]⟩]

def malformedLog (b : Buffers) : List Event :=
  [⟨b.entry+592,4,[]⟩,
   ⟨b.entry+596,4,[]⟩]

def violationLog (b : Buffers) : List Event :=
  [⟨b.entry+600,4,[]⟩]

end Quic.FrameAck.ARM64
