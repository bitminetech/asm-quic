import Expected.QuicOnAckProvenanceLinks

namespace Quic.OnAck.Linked.Provenance

set_option maxHeartbeats 3000000

theorem control : ControlExpected := by
  intro target
  cases target <;> decide +kernel

theorem callBytes : CallBytesExpected := by
  intro target
  cases target <;> decide +kernel

end Quic.OnAck.Linked.Provenance
