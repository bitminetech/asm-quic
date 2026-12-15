import Expected.QuicCheckEventImages
import Reference.QuicCheckEvent

namespace Quic.CheckEvent

set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

theorem bound (p : Quic.Put24.Contract.Profile) : Linked.bound p = true := by
  cases p <;> decide +kernel

end Quic.CheckEvent
