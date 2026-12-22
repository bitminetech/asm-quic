import Expected.QuicOnAckARM64DetectionPath
import Expected.QuicOnAckARM64GrowthExecute
import Expected.QuicOnAckGrowthEffect

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

abbrev GrowthTrace (α : Type) := DetectTrace (Sum GrowthLog α)

end Quic.OnAck.ARM64
