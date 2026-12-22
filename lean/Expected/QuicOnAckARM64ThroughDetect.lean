import Expected.QuicOnAckARM64DetectEnv
import Expected.QuicOnAckARM64ThroughSample
import Expected.QuicOnAckDetectorAgrees
import Expected.QuicOnAckTiming

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

open Arm64
abbrev DetectTrace (α : Type) := SampleTrace (Sum DetectLog α)

end Quic.OnAck.ARM64
