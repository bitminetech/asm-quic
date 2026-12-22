import Expected.QuicFrameAckSegment

namespace Quic.FrameAck.Registered
open Quic.Baseline
variable {wire : Wire}

def clipped (k : ReadKind) (wire : Wire) : Address := BitVec.ofNat 64 (window k wire).length

end Quic.FrameAck.Registered
