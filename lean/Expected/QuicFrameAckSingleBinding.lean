import Expected.QuicFrameAckSingleSlots
import Expected.QuicTPReadArguments

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

def arg (p : Profile) (b : Buffers) (off : Nat) := relativeAddress (b.slot p) off

end Quic.FrameAck.Registered
