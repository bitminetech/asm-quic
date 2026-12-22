import Expected.QuicOnAckRound

namespace Quic.OnAck.Registered
def visitLimit (b : Buffers) (rs : List Range) := 80 + 12*rs.length + budgetGone b

end Quic.OnAck.Registered
