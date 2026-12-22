import Expected.QuicFrameAckSpaceChoice
import Expected.QuicFrameAckX86Setup

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

def arithmeticLog (b : Buffers) : List Event :=
  [⟨b.entry+186,3,[]⟩,
   ⟨b.entry+189,3,[]⟩,
   ⟨b.entry+192,3,[]⟩,
   ⟨b.entry+195,3,[]⟩,
   ⟨b.entry+198,3,[]⟩,
   ⟨b.entry+201,7,[]⟩,
   ⟨b.entry+208,4,[]⟩]

end Quic.FrameAck.X86_64
