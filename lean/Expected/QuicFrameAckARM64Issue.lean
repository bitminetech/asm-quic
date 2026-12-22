import Expected.QuicFrameAckARM64ThroughEcn
import Expected.QuicFrameAckDelivery

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

variable {os : OS}

def issueLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+552,4,[]⟩,
   ⟨b.entry+556,4,[]⟩,
   ⟨b.entry+560,4,[(.write,cell os.profile b 176,16)]⟩,
   ⟨b.entry+564,4,[(.read,workAt b 88,8)]⟩,
   ⟨b.entry+568,4,[(.write,cell os.profile b 192,16)]⟩,
   ⟨b.entry+572,4,[]⟩,
   ⟨b.entry+576,4,[]⟩]

end Quic.FrameAck.ARM64
