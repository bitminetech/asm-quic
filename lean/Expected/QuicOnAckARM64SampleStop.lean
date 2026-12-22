import Expected.QuicOnAckStops
import Expected.QuicRTTSampleARM64Baseline
import Std.Tactic.BVDecide

namespace Quic.OnAck.ARM64
open Quic.OnAck.Registered
open Quic.RTTSample (relativeAddress)
open Quic.RTTSample.ARM64 (Fetched program)
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

def sampleRet (b : Baseline.Address) := relativeAddress b 184

def sampleRaw (b : Buffers) (s t : Arm64.State) : Prop :=
  ∃ es, StopsAt (sampleRet (b.child .rtt)) es ∧
    Fetched (program (b.child .rtt)) s es t

end Quic.OnAck.ARM64
