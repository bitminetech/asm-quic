import Expected.QuicFrameAckARM64FirstRead

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def firstAdvanceLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+264,4,[(.read,cell os.profile b 112,16)]⟩,
   ⟨b.entry+268,4,[(.read,cell os.profile b 128,8)]⟩,
   ⟨b.entry+272,4,[]⟩,
   ⟨b.entry+276,4,[]⟩]

def extraAdvanceLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+412,4,[(.read,cell os.profile b 136,16)]⟩,
   ⟨b.entry+416,4,[]⟩,
   ⟨b.entry+420,4,[]⟩]

end Quic.FrameAck.ARM64
