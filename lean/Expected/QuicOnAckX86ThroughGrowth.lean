import Expected.QuicOnAckGrowthEffect
import Expected.QuicOnAckX86DetectionPath
import Expected.QuicOnAckX86GrowthExecute

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

abbrev GrowthTrace (α : Type) := DetectTrace (Sum GrowthLog α)

end Quic.OnAck.X86_64
