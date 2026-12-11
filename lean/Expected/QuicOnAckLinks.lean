import Models.QuicOnAckLinked

namespace Quic.OnAck.Linked

def ControlExpected : Prop :=
  ∀ t : Target, (profile t).controlChecked = true

def CallBytesExpected : Prop :=
  ∀ t : Target, (profile t).bytesChecked = true

end Quic.OnAck.Linked
