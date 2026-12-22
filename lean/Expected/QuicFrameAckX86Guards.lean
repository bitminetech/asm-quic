import Expected.QuicFrameAckX86ByteState

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def firstGuardLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+216,3,[]⟩,
   ⟨b.entry+219,3,[]⟩,
   ⟨b.entry+222,3,[]⟩,
   ⟨b.entry+225,2,[]⟩]

def extraGuardLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+402,3,[]⟩,
   ⟨b.entry+405,3,[]⟩,
   ⟨b.entry+408,3,[]⟩,
   ⟨b.entry+411,2,[]⟩]

end Quic.FrameAck.X86_64
