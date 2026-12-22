import Expected.QuicFrameAckARM64Sent
import Expected.QuicFrameAckRounds

namespace Quic.FrameAck.ARM64

open Arm64
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def byteIndex : ReadKind → Nat
  | .first => 56
  | .extra => 93

def byteOffset (k : ReadKind) := 4 * byteIndex k

end Quic.FrameAck.ARM64
