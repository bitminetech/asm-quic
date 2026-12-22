import Expected.QuicFrameAckRows
import Expected.QuicFrameAckX86ThroughLimit

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 1100000

variable {os : OS}

def seedLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+359,3,[]⟩,
   ⟨b.entry+362,3,[]⟩,
   ⟨b.entry+365,5,[(.write,cell os.profile b 16,8)]⟩,
   ⟨b.entry+370,4,[(.read,cell os.profile b 0,8)]⟩,
   ⟨b.entry+374,3,[(.write,workAt b 128,8)]⟩,
   ⟨b.entry+377,4,[(.write,workAt b 136,8)]⟩,
   ⟨b.entry+381,9,[(.write,cell os.profile b 24,8)]⟩]

end Quic.FrameAck.X86_64
