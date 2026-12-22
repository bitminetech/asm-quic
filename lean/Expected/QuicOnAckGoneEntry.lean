import Expected.QuicOnAckGoneNode

namespace Quic.OnAck.Registered
open Quic.Baseline
set_option maxHeartbeats 1000000
set_option maxRecDepth 30000

structure LiveRow (row : Receipt) : Prop where
  live : row.occupied = true
  space : RecordGone.packetSpace row.info.toNat < 3
  frames : RecordGone.frameCount row.info.toNat ≤ 6

end Quic.OnAck.Registered
