import Expected.QuicCCAckedRFCARM64Baseline
import Expected.QuicOnAckGrowthEnd
import Std.Tactic

namespace Quic.OnAck.ARM64
open Quic.OnAck.Registered
open Quic.CCAckedRFC.ARM64 (program)
open Quic.CCAcked.ARM64 (Fetched)
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

def growthReturn (b : Baseline.Address) := ReturnsAt b [12,136,144]

def growthRaw (b : Buffers) (s t : Arm64.State) : Prop :=
  ∃ es, EndsWith (growthReturn (b.child .growth)) es ∧
    Fetched (program (b.child .growth)) s es t

end Quic.OnAck.ARM64
