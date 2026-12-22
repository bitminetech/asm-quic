import Expected.QuicFrameAckX86Tests

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def firstEmptyLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+330,2,[]⟩,
   ⟨b.entry+332,2,[]⟩]

def extraEmptyLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+498,2,[]⟩]

end Quic.FrameAck.X86_64
