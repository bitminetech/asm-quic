import Expected.QuicFrameAckDelivery
import Expected.QuicFrameAckX86ThroughEcn

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 600000

variable {os : OS}

def issueLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+671,5,[]⟩,
   ⟨b.entry+676,3,[]⟩,
   ⟨b.entry+679,3,[]⟩,
   ⟨b.entry+682,3,[(.write,cell os.profile b 112,8)]⟩,
   ⟨b.entry+685,4,[(.write,cell os.profile b 120,8)]⟩,
   ⟨b.entry+689,5,[(.read,cell os.profile b 24,8)]⟩,
   ⟨b.entry+694,4,[(.write,cell os.profile b 128,8)]⟩,
   ⟨b.entry+698,4,[(.read,workAt b 88,8)]⟩,
   ⟨b.entry+702,4,[(.write,cell os.profile b 136,8)]⟩,
   ⟨b.entry+706,3,[]⟩,
   ⟨b.entry+709,4,[(.read,cell os.profile b 0,8)]⟩]

end Quic.FrameAck.X86_64
