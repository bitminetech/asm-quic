import Expected.QuicOnAckX86ThroughDetect
import Expected.QuicOnAckX86TimingBound

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

def detectCharge {α : Type} (charge : α → Nat) :=
  sampleCharge (Sum.elim DetectLoss.Machine.X86_64.count charge)

end Quic.OnAck.X86_64
