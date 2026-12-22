import Expected.QuicFrameAckX86RowStore

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def rowNextLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+595,5,[(.read,cell os.profile b 24,8),(.write,cell os.profile b 24,8)]⟩,
   ⟨b.entry+600,5,[(.read,cell os.profile b 8,8),(.write,cell os.profile b 8,8)]⟩,
   ⟨b.entry+605,5,[]⟩]

end Quic.FrameAck.X86_64
