import Expected.QuicFrameAckX86Publish

namespace Quic.FrameAck.X86_64

open X86
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 40000
set_option maxHeartbeats 7000000

open Quic.HeapFree.Registered (Event)
def truncLog (b : Buffers) : List Event :=
  [⟨b.entry+747,2,[]⟩,⟨b.entry+749,5,[]⟩]

end Quic.FrameAck.X86_64
