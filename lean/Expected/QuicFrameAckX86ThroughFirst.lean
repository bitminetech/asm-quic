import Expected.QuicFrameAckX86FirstParsed
import Expected.QuicFrameAckX86ThroughDelay

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {a : Invocation os}

def throughFirstLog (a : Invocation os) (x : Packet) (delay : Nat) (suffix : Wire) (rest : Children Cpu) :=
  scaledLog a x delay (singleChildren a rest) ++
    firstParsedLog a rest (a.b.packet + BitVec.ofNat 64 (x.first + (x.wire.length-suffix.length))) suffix

end Quic.FrameAck.X86_64
