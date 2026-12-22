import Expected.QuicFrameAckX86Walk

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def failedShort (os : OS) (b : Buffers) :=
  (truncLog b ++ (resultLog os b ++ restoreLog os.profile b))

def failedRange (os : OS) (b : Buffers) :=
  (malformedLog b ++ (positionLog os b ++ (resultLog os b ++ restoreLog os.profile b)))

end Quic.FrameAck.X86_64
