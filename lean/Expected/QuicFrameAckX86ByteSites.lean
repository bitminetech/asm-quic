import Expected.QuicFrameAckRounds
import Expected.QuicFrameAckX86Sent

namespace Quic.FrameAck.X86_64

open X86
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def byteOffset : ReadKind → Nat
  | .first => 263
  | .extra => 444

end Quic.FrameAck.X86_64
