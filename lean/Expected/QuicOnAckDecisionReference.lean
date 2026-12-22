import Expected.QuicOnAckDecision

namespace Quic.OnAck.Registered

open Quic.Baseline
def optional (w : Address) : Option Nat := if w = -1 then none else some w.toNat

end Quic.OnAck.Registered
