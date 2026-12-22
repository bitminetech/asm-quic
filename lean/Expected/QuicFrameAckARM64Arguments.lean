import Expected.QuicFrameAckARM64Guards

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def firstArgumentsLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+244,4,[]⟩,
   ⟨b.entry+248,4,[]⟩,
   ⟨b.entry+252,4,[]⟩]

def extraArgumentsLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+392,4,[]⟩,
   ⟨b.entry+396,4,[]⟩,
   ⟨b.entry+400,4,[]⟩]

end Quic.FrameAck.ARM64
