import Expected.QuicFrameAckX86LoopGate

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

variable {os : OS}

def gapGuardLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+509,3,[]⟩,
   ⟨b.entry+512,5,[(.read,cell os.profile b 56,8)]⟩,
   ⟨b.entry+517,5,[(.read,cell os.profile b 64,8)]⟩,
   ⟨b.entry+522,4,[]⟩,
   ⟨b.entry+526,5,[(.read,cell os.profile b 16,8)]⟩,
   ⟨b.entry+531,3,[]⟩,
   ⟨b.entry+534,6,[]⟩]

end Quic.FrameAck.X86_64
