import Expected.QuicOnAckARM64Frame
import Expected.QuicOnAckBranch
import Expected.QuicOnAckShared

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 28000000

def callOffset : Call → Nat
  | .choose => 88
  | .lookup => 356
  | .retire => 528
  | .sample => 612
  | .detect => 636
  | .rescan => 676
  | .grow => 740
  | .tidy => 760
  | .evidence => 796
  | .timer => 832

def resume (b : Buffers) (j : Call) := b.entry + BitVec.ofNat 64 (callOffset j + 4)

end Quic.OnAck.ARM64
