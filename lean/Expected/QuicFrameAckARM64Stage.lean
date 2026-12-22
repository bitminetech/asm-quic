import Expected.QuicFrameAckARM64Prepare

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def firstStageLog (os : OS) (b : Buffers) (cur : Address) (wire : Wire) : List Event :=
  firstPrepareLog os b ++
    (copyLog (byteLog .first os.profile b cur) 0 (window .first wire).length ++ firstArgumentsLog os b)

def extraStageLog (os : OS) (b : Buffers) (cur : Address) (wire : Wire) : List Event :=
  extraPrepareLog os b ++
    (copyLog (byteLog .extra os.profile b cur) 0 (window .extra wire).length ++ extraArgumentsLog os b)

end Quic.FrameAck.ARM64
