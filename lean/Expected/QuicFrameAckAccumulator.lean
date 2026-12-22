import Expected.QuicFrameAckRows

namespace Quic.FrameAck.Registered
open Quic.Baseline
def packetIndex (x : Packet) (wire : Wire) := x.first + (x.wire.length-wire.length)

def pointer (b : Buffers) (x : Packet) (wire : Wire) :=
  b.packet + BitVec.ofNat 64 (packetIndex x wire)

end Quic.FrameAck.Registered
