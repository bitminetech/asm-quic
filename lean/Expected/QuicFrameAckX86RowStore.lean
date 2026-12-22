import Expected.QuicFrameAckX86RowLocate

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def rowStoreLog (os : OS) (b : Buffers) (i : Nat) : List Event :=
  [⟨b.entry+588,3,[(.write,workAt b (rowOffset i),8)]⟩,
   ⟨b.entry+591,4,[(.write,workAt b (rowOffset i+8),8)]⟩]

end Quic.FrameAck.X86_64
