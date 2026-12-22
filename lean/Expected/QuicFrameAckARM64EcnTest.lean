import Expected.QuicFrameAckARM64Reject

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def ecnTestLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+496,4,[(.read,workAt b 96,8)]⟩,
   ⟨b.entry+500,4,[]⟩,
   ⟨b.entry+504,4,[]⟩]

open Arm64

end Quic.FrameAck.ARM64
