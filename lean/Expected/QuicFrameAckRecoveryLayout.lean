import Expected.QuicFrameAckAccumulator
import Expected.QuicFrameAckDecoderLink
import Expected.QuicFrameAckDelivery

namespace Quic.FrameAck.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

variable {p : Profile}

namespace RecoveryLayout
end RecoveryLayout

def recoverSite (p : Profile) := Call.recover.index p
end Quic.FrameAck.Registered
