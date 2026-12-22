import Expected.QuicFrameAckX86EcnCall

namespace Quic.FrameAck.X86_64

open X86
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

def ecnCheck (b : Buffers) : List Quic.HeapFree.Registered.Event :=
  [⟨b.entry+653,3,[]⟩,⟨b.entry+656,2,[]⟩]

end Quic.FrameAck.X86_64
