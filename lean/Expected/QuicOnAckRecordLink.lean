import Expected.QuicOnAckFields
import Expected.QuicOnAckSpaceLink
import Expected.QuicRecordAtContract

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def recordInOffset : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 144
  | .linuxRV => 160
  | _ => 80

def recordIn (p : Profile) (b : Buffers) := cell p b (recordInOffset p)
namespace Pass

variable {p : Profile} {b : Buffers}

end Pass
end Quic.OnAck.Registered
