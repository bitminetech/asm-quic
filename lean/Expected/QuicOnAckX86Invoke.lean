import Expected.QuicOnAckBranch
import Expected.QuicOnAckShared
import Expected.QuicOnAckX86Frame
import Expected.QuicV3X86_64State
import Requirements.QuicVgetX86_64

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 28000000

def callOffset : Call → Nat
  | .choose => 92
  | .lookup => 359
  | .retire => 549
  | .sample => 646
  | .detect => 690
  | .rescan => 736
  | .grow => 814
  | .tidy => 838
  | .evidence => 880
  | .timer => 922

def resume (b : Buffers) (j : Call) := b.entry + BitVec.ofNat 64 (callOffset j + 5)

end Quic.OnAck.X86_64
