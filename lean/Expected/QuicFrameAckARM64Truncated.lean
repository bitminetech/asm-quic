import Expected.QuicFrameAckARM64Publish

namespace Quic.FrameAck.ARM64

open Arm64
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 40000
set_option maxHeartbeats 7000000

open Quic.HeapFree.Registered (Event)
def truncLog (b : Buffers) : List Event :=
  [⟨b.entry+616,4,[]⟩,⟨b.entry+620,4,[]⟩]

end Quic.FrameAck.ARM64
