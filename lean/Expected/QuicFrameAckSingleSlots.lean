import Expected.QuicCidIsReference
import Expected.QuicCopyContract
import Expected.QuicFrameAckDecoderLink
import Expected.QuicTPReadWindow

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
def Buffers.slot (b : Buffers) (p : Profile) : Address :=
  b.fp p + BitVec.ofNat 64 (sharedOffset p)

variable {p : Profile} {b : Buffers}

namespace Geometry

end Geometry
end Quic.FrameAck.Registered
