import Expected.QuicFrameAckARM64Ready
import Expected.QuicFrameAckARM64Setup
import Expected.QuicFrameAckOutput

namespace Quic.FrameAck.ARM64

open Arm64
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 40000
set_option maxHeartbeats 7000000

open Quic.HeapFree.Registered (Event)
variable {os : OS}

def resultLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+624,4,[(.read,cell os.profile b 208,8)]⟩,
   ⟨b.entry+628,4,[(.write,b.result,16)]⟩,
   ⟨b.entry+632,4,[]⟩]

end Quic.FrameAck.ARM64
