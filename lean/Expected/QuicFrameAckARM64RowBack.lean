import Expected.QuicFrameAckARM64RowNext

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def rowBackLog (os : OS) (b : Buffers) (i : Nat) :=
  rowCheckLog os b ++ (rowLocateLog os b ++ (rowStoreLog os b i ++ rowNextLog os b))

end Quic.FrameAck.ARM64
