import Expected.QuicFrameAckX86GapGuard

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

variable {os : OS}

def widthGuardLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+540,3,[]⟩,
   ⟨b.entry+543,3,[]⟩,
   ⟨b.entry+546,6,[]⟩]

end Quic.FrameAck.X86_64
