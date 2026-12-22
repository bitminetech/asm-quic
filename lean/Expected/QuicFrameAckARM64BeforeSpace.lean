import Expected.QuicFrameAckARM64SpaceRun

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def beforeSpaceLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+88,4,[(.read,cell os.profile b 216,8)]⟩,
   ⟨b.entry+92,4,[(.read,workAt b 88,8)]⟩,
   ⟨b.entry+96,4,[]⟩,
   ⟨b.entry+100,4,[]⟩,
   ⟨b.entry+104,4,[(.write,cell os.profile b 160,8)]⟩,
   ⟨b.entry+108,4,[]⟩,
   ⟨b.entry+112,4,[]⟩]

end Quic.FrameAck.ARM64
