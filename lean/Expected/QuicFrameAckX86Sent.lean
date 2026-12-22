import Expected.QuicFrameAckX86ThroughSpace

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def sentLog (k : SpaceID) (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+143,5,[(.read,cell os.profile b 104,8)]⟩,
   ⟨b.entry+148,4,[]⟩,
   ⟨b.entry+152,4,[(.read,workAt b 64,8)]⟩,
   ⟨b.entry+156,4,[(.read,b.connection+k.offset+8,8)]⟩,
   ⟨b.entry+160,6,[]⟩]

end Quic.FrameAck.X86_64
