import Expected.QuicFrameAckARM64RowLocate

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def rowStoreLog (os : OS) (b : Buffers) (i : Nat) : List Event :=
  [⟨b.entry+480,4,[(.write,workAt b (rowOffset i),16)]⟩]

end Quic.FrameAck.ARM64
