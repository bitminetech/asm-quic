import Expected.QuicFrameAckX86EcnTest

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def ecnPrepLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+617,8,[(.read,cell os.profile b 152,8)]⟩,
   ⟨b.entry+625,5,[]⟩,
   ⟨b.entry+630,3,[]⟩,
   ⟨b.entry+633,3,[(.write,cell os.profile b 32,8)]⟩,
   ⟨b.entry+636,3,[]⟩,
   ⟨b.entry+639,4,[(.write,cell os.profile b 40,8)]⟩,
   ⟨b.entry+643,5,[]⟩]

end Quic.FrameAck.X86_64
