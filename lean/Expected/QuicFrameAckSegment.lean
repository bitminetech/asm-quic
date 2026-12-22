import Expected.QuicFrameAckDecoderResult
import Expected.QuicFrameAckSingleBinding

namespace Quic.FrameAck.Registered

open Quic.Baseline
inductive ReadKind where
  | first
  | extra
  deriving DecidableEq

def capacity : ReadKind → Nat
  | .first => 8
  | .extra => 16

def window (k : ReadKind) (wire : Wire) := wire.take (capacity k)

/-- The decoder compares the one-past pointer as an unsigned machine word. -/
def EndValid (b : Buffers) := b.packet.toNat + b.stop < 2^64

variable {b : Buffers} {wire : Wire} {k : ReadKind}

end Quic.FrameAck.Registered
