import Models.QuicOnAckReboundLinks

namespace Quic.OnAck.Linked.Rebound

def ControlExpected : Prop :=
  ∀ t : Target, (profile t).controlChecked = true

def CallBytesExpected : Prop :=
  ∀ t : Target, (profile t).bytesChecked = true

end Quic.OnAck.Linked.Rebound
