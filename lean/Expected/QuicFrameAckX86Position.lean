import Expected.QuicFrameAckX86Truncated

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def positionLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+734,3,[]⟩,
   ⟨b.entry+737,8,[(.read,cell os.profile b 152,8)]⟩,
   ⟨b.entry+745,2,[]⟩]

end Quic.FrameAck.X86_64
