import Expected.QuicFrameAckX86Arithmetic
import Expected.QuicFrameAckX86ThroughSent

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def readDelayLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+166,4,[(.read,workAt b 80,8)]⟩,
   ⟨b.entry+170,5,[(.write,cell os.profile b 8,8)]⟩,
   ⟨b.entry+175,4,[(.read,workAt b 72,8)]⟩,
   ⟨b.entry+179,7,[(.read,b.connection+2088,8)]⟩]

end Quic.FrameAck.X86_64
