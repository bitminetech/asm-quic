import Expected.QuicFrameAckARM64EcnTest

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def ecnPrepLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+508,4,[(.read,cell os.profile b 216,8)]⟩,
   ⟨b.entry+512,4,[]⟩,
   ⟨b.entry+516,4,[]⟩,
   ⟨b.entry+520,4,[(.write,cell os.profile b 96,16)]⟩,
   ⟨b.entry+524,4,[]⟩,
   ⟨b.entry+528,4,[]⟩]

end Quic.FrameAck.ARM64
