import Expected.QuicOnAckLinks

namespace Quic.OnAck.Linked

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem linked_control : ControlExpected := by
  intro t
  cases t <;> decide +kernel

theorem linked_call_bytes : CallBytesExpected := by
  intro t
  cases t <;> decide +kernel

end Quic.OnAck.Linked
