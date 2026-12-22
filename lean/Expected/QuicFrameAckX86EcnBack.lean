import Expected.QuicFrameAckX86EcnCheck

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def ecnBackLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+658,8,[(.read,cell os.profile b 152,8)]⟩,
   ⟨b.entry+666,5,[(.read,cell os.profile b 72,8)]⟩]

end Quic.FrameAck.X86_64
