import Expected.QuicFrameAckARM64EcnCall

namespace Quic.FrameAck.ARM64

open Arm64
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

def ecnCheck (b : Buffers) : List Quic.HeapFree.Registered.Event :=
  [⟨b.entry+536,4,[]⟩]

end Quic.FrameAck.ARM64
