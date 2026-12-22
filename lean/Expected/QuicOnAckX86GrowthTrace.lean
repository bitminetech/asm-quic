import Expected.QuicOnAckGrowthRound
import Expected.QuicOnAckX86ThroughGrowth

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {α : Type}

def growthCharge {α : Type} (charge : α → Nat) :=
  detectCharge (Sum.elim (List.length (α := CCAcked.TraceEvent)) charge)

end Quic.OnAck.X86_64
