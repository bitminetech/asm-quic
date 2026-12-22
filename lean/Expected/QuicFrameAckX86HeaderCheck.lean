import Expected.QuicFrameAckX86ThroughHeader

namespace Quic.FrameAck.X86_64

open X86
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

def headerCheck (b : Buffers) : List Quic.HeapFree.Registered.Event :=
  [⟨b.entry+99,3,[]⟩,⟨b.entry+102,6,[]⟩]

end Quic.FrameAck.X86_64
