import Expected.QuicOnAckStops
import Expected.QuicRTTSampleX86_64Baseline
import Std.Tactic.BVDecide

namespace Quic.OnAck.X86_64
open X86
open Quic.OnAck.Registered
open Quic.RTTSample (relativeAddress)
open Quic.RTTSample.X86_64 (Fetched)
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

def sampleRet (b : Baseline.Address) := relativeAddress b 238

def sampleRaw (b : Buffers) (s t : Cpu) : Prop :=
  ∃ es, StopsAt (sampleRet (b.child .rtt)) es ∧
    Fetched (b.child .rtt) s es t

end Quic.OnAck.X86_64
