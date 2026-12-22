import Expected.QuicFrameAckX86FirstRead

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 600000

variable {os : OS}

def firstAdvanceLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+315,5,[(.read,cell os.profile b 48,8)]⟩,
   ⟨b.entry+320,3,[]⟩,
   ⟨b.entry+323,5,[(.read,cell os.profile b 56,8)]⟩,
   ⟨b.entry+328,2,[]⟩]

def extraAdvanceLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+486,5,[(.read,cell os.profile b 72,8)]⟩,
   ⟨b.entry+491,5,[(.read,cell os.profile b 80,8)]⟩,
   ⟨b.entry+496,2,[]⟩]

end Quic.FrameAck.X86_64
