import Expected.QuicOnAckDetectorAgrees
import Expected.QuicOnAckTiming
import Expected.QuicOnAckX86DetectEnv
import Expected.QuicOnAckX86ThroughSample

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

abbrev DetectTrace (α : Type) := SampleTrace (Sum DetectLog α)

end Quic.OnAck.X86_64
