import Expected.QuicOnAckARM64TimerChild

namespace Quic.OnAck.ARM64

open Arm64
open Quic.Baseline Quic.OnAck.Registered
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

abbrev TimerEvents := List TimerEvent

end Quic.OnAck.ARM64
