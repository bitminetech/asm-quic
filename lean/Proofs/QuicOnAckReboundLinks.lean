import Expected.QuicOnAckReboundLinks

namespace Quic.OnAck.Linked.Rebound

set_option maxHeartbeats 3000000

theorem control : ControlExpected := by
  intro target
  cases target <;> decide +kernel

theorem callBytes : CallBytesExpected := by
  intro target
  cases target <;> decide +kernel

end Quic.OnAck.Linked.Rebound
