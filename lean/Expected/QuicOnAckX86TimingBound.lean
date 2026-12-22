import Expected.QuicOnAckTiming
import Expected.QuicOnAckX86ThroughSample

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

def sampleCharge {α : Type} (charge : α → Nat) :=
  sentCharge (Sum.elim (List.length (α := RTTSample.TraceEvent)) charge)

end Quic.OnAck.X86_64
