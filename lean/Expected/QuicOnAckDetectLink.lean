import Expected.QuicOnAckLoan
import Expected.QuicOnAckRegions

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
set_option maxHeartbeats 8000000
set_option maxRecDepth 50000

variable {p : Profile} {b : Buffers}

def detectArgOffset : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 8
  | .linuxRV => 120
  | _ => 40

def detectArg (p : Profile) (b : Buffers) := cell p b (detectArgOffset p)

def detectBuffers (p : Profile) (b : Buffers) : DetectLoss.Registered.Buffers :=
  ⟨b.child .detect,b.arena,detectArg p b,childSP p b,b.entry+BitVec.ofNat 64 (Call.detect.next p),b.extent⟩

end Quic.OnAck.Registered
