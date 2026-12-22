import Expected.QuicFrameAckARM64ThroughGap

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def widthLog (os : OS) (b : Buffers) (i prior gap len : Nat) : List Event :=
  if prior < gap+2 then [] else widthGuardLog os b ++
    if gap+2+len ≤ prior then rowBackLog os b i else []

end Quic.FrameAck.ARM64
