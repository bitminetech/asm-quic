import Expected.QuicOnAckARM64ThroughGrowth
import Expected.QuicOnAckGrowthRound

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {α : Type}

def growthCharge {α : Type} (charge : α → Nat) :=
  detectCharge (Sum.elim (List.length (α := CCAcked.TraceEvent)) charge)

end Quic.OnAck.ARM64
