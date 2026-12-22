import Expected.QuicFrameAckX86SpaceRun

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def beforeSpaceLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+108,8,[(.read,cell os.profile b 152,8)]⟩,
   ⟨b.entry+116,4,[(.read,workAt b 88,8)]⟩,
   ⟨b.entry+120,3,[]⟩,
   ⟨b.entry+123,5,[(.write,cell os.profile b 96,8)]⟩,
   ⟨b.entry+128,5,[]⟩,
   ⟨b.entry+133,5,[]⟩]

end Quic.FrameAck.X86_64
