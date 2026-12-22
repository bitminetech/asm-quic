import Expected.QuicFrameAckOutput
import Expected.QuicFrameAckX86Ready
import Expected.QuicFrameAckX86Setup

namespace Quic.FrameAck.X86_64

open X86
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 40000
set_option maxHeartbeats 7000000

open Quic.HeapFree.Registered (Event)
variable {os : OS}

def resultLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+754,8,[(.read,cell os.profile b 144,8)]⟩,
   ⟨b.entry+762,3,[(.write,b.result,8)]⟩,
   ⟨b.entry+765,4,[(.write,b.result+8,8)]⟩,
   ⟨b.entry+769,2,[]⟩]

end Quic.FrameAck.X86_64
