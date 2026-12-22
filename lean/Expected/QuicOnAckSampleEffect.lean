import Expected.QuicOnAckSampleLink

namespace Quic.OnAck.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt written)
open Quic.RTTSample (Estimator confirmed flagsOffset delayOffset transition writeEstimate unset)
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

structure SampleInput where
  prior : Estimator
  handshake : Bool
  cap : Address
  latest : Address
  delay : Address
  now : Address

def sampleInput (b : Buffers) (m : Bytes) (v w : Address) : SampleInput :=
  ⟨RTTSample.snapshot (wordAt m) b.connection,confirmed (wordAt m (b.connection+flagsOffset)),
    wordAt m (b.connection+delayOffset),v,w,receivedAt b m⟩

def SampleInput.result (x : SampleInput) :=
  transition x.prior x.handshake x.cap x.latest x.delay x.now

def sampleEffect (b : Buffers) (m : Bytes) (v w : Address) :=
  let x := sampleInput b m v w
  writeEstimate written m b.connection (decide (x.prior.first = unset)) x.result

end Quic.OnAck.Registered
