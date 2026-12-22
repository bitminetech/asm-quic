import Expected.QuicOnAckARM64ThroughDetect
import Expected.QuicOnAckARM64TimingBound

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

open Arm64
def detectCharge {α : Type} (charge : α → Nat) :=
  sampleCharge (Sum.elim DetectLoss.Machine.ARM64.count charge)

end Quic.OnAck.ARM64
