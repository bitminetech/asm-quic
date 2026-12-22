import Expected.QuicFrameAckARM64LoopGate

namespace Quic.FrameAck.ARM64
open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def gapGuardLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+432,4,[]⟩,
   ⟨b.entry+436,4,[(.read,cell os.profile b 120,16)]⟩,
   ⟨b.entry+440,4,[]⟩,
   ⟨b.entry+444,4,[]⟩,
   ⟨b.entry+448,4,[]⟩]

end Quic.FrameAck.ARM64
