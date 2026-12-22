import Expected.QuicOnAckX86VisitBound

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {α : Type}

abbrev SentLog (α : Type) := List (Observation (Sum SpaceLog (Sum RecordLog (Sum RecordGone.X86_64.History α))))

end Quic.OnAck.X86_64
