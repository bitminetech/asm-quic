import Expected.QuicOnAckARM64SampleExecute

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

abbrev SampleTrace (α : Type) := SentLog (Sum SampleLog α)

end Quic.OnAck.ARM64
