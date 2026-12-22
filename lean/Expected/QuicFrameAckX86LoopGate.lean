import Expected.QuicFrameAckX86Loop
import Expected.QuicFrameAckX86PairParsed

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def loopGateLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+390,6,[(.read,cell os.profile b 8,8)]⟩,
   ⟨b.entry+396,6,[]⟩]

end Quic.FrameAck.X86_64
