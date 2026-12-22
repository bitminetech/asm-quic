import Expected.QuicFrameAckARM64ThroughSpace

namespace Quic.FrameAck.ARM64
open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def sentLog (k : SpaceID) (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+120,4,[(.read,cell os.profile b 168,8)]⟩,
   ⟨b.entry+124,4,[]⟩,
   ⟨b.entry+128,4,[(.read,b.connection+k.offset+8,8)]⟩,
   ⟨b.entry+132,4,[(.read,workAt b 64,8)]⟩,
   ⟨b.entry+136,4,[]⟩,
   ⟨b.entry+140,4,[]⟩]

end Quic.FrameAck.ARM64
