import Expected.QuicFrameAckX86Reject

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def ecnTestLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+610,5,[(.read,workAt b 96,8)]⟩,
   ⟨b.entry+615,2,[]⟩]

end Quic.FrameAck.X86_64
