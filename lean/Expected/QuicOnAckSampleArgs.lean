import Expected.QuicOnAckTimeSet
import Expected.QuicRTTSampleContract

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
def latestSlot : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 16
  | .linuxRV => 128
  | _ => 48

def latestPtr (p : Profile) (b : Buffers) := cell p b (latestSlot p)
def delayPtr (p : Profile) (b : Buffers) := cell p b (latestSlot p+8)

variable {p : Profile} {b : Buffers} {m t : Bytes} {slots : List (Nat × Address)} {v w : Address}

end Quic.OnAck.Registered
