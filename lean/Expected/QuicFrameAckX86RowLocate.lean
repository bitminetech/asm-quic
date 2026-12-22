import Expected.QuicFrameAckX86RowCheck

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def rowLocateLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+580,4,[]⟩,
   ⟨b.entry+584,4,[(.read,cell os.profile b 0,8)]⟩]

end Quic.FrameAck.X86_64
