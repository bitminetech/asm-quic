import Expected.QuicFrameAckX86ThroughFirst

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def firstLimitLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+343,3,[]⟩,
   ⟨b.entry+346,4,[(.read,workAt b 64,8)]⟩,
   ⟨b.entry+350,3,[]⟩,
   ⟨b.entry+353,6,[]⟩]

end Quic.FrameAck.X86_64
