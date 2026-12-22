import Expected.QuicOnAckX86TimerChild

namespace Quic.OnAck.X86_64

open X86
open Quic.Baseline Quic.OnAck.Registered
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

abbrev TimerEvents := List TimerEvent

end Quic.OnAck.X86_64
