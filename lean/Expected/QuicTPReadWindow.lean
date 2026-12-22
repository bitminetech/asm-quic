import Reference.QuicTPRead
import Reference.QuicVget

namespace Quic.TPRead
open EthLib.Networking.Quic

/-- Bytes copied into the local slot before a vget call. -/
def window (wire : Wire) := wire.take 8

def width : Wire → Nat
  | [] => 0
  | b :: _ => Varint.tailLength (Varint.selector b) + 1

end Quic.TPRead
