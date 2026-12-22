import Expected.QuicFrameAckARM64EcnCheck

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def ecnBackLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+540,4,[(.read,cell os.profile b 216,8)]⟩,
   ⟨b.entry+544,4,[(.read,cell os.profile b 136,8)]⟩,
   ⟨b.entry+548,4,[]⟩]

end Quic.FrameAck.ARM64
