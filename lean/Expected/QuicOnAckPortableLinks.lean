import Models.QuicOnAckPortableLinks

namespace Quic.OnAck.Linked.Portable

def ControlExpected : Prop :=
  ∀ t : Target, (profile t).controlChecked = true

def CallBytesExpected : Prop :=
  ∀ t : Target, (profile t).bytesChecked = true

end Quic.OnAck.Linked.Portable
