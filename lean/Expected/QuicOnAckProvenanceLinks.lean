import Models.QuicOnAckProvenanceLinks

namespace Quic.OnAck.Linked.Provenance

def ControlExpected : Prop :=
  ∀ t : Target, (profile t).controlChecked = true

def CallBytesExpected : Prop :=
  ∀ t : Target, (profile t).bytesChecked = true

end Quic.OnAck.Linked.Provenance
