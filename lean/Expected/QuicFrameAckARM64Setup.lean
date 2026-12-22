import Expected.QuicFrameAckARM64SaveFrame
import Expected.QuicFrameAckWork

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def setupLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+28,4,[]⟩,
   ⟨b.entry+32,4,[]⟩,
   ⟨b.entry+36,4,[(.read,b.request,16)]⟩,
   ⟨b.entry+40,4,[]⟩,
   ⟨b.entry+44,4,[(.read,b.request+16,16)]⟩,
   ⟨b.entry+48,4,[(.write,workAt b 96,16)]⟩,
   ⟨b.entry+52,4,[(.read,b.request+32,8)]⟩,
   ⟨b.entry+56,4,[]⟩,
   ⟨b.entry+60,4,[(.write,cell os.profile b 208,16)]⟩,
   ⟨b.entry+64,4,[]⟩,
   ⟨b.entry+68,4,[]⟩,
   ⟨b.entry+72,4,[]⟩,
   ⟨b.entry+76,4,[]⟩]

end Quic.FrameAck.ARM64
