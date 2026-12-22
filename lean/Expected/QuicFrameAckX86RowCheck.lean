import Expected.QuicFrameAckX86WidthGuard

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def rowCheckLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+552,3,[]⟩,
   ⟨b.entry+555,3,[]⟩,
   ⟨b.entry+558,5,[(.write,cell os.profile b 16,8)]⟩,
   ⟨b.entry+563,5,[(.read,cell os.profile b 24,8)]⟩,
   ⟨b.entry+568,6,[]⟩,
   ⟨b.entry+574,6,[]⟩]

end Quic.FrameAck.X86_64
