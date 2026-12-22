import Expected.QuicOnAckARM64ThroughSample
import Expected.QuicOnAckTiming

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def sampleCharge {α : Type} (charge : α → Nat) :=
  sentCharge (Sum.elim (List.length (α := RTTSample.TraceEvent)) charge)

end Quic.OnAck.ARM64
