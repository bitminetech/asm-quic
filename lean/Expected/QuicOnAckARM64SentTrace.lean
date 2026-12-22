import Expected.QuicOnAckARM64VisitBound

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

open Arm64
variable {α : Type}

abbrev SentLog (α : Type) := List (Observation (Sum SpaceLog (Sum RecordLog (Sum RecordGone.ARM64.History α))))

end Quic.OnAck.ARM64
