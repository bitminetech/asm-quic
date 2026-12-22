import Expected.QuicOnAckARM64ThroughTimer

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

open Arm64

structure Code (a : Invocation os) where
  space : SpaceImage a
  record : RecordImage a
  gone : GoneImage a
  sample : SampleImage a
  detect : DetectImage a
  growth : GrowthImage a
  tidy : TidyEnv a
  timer : TimerAccess a

def children (a : Invocation os) (y : GoneEnv a) (env : DetectEnv a) := (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env (growthChildren a (tidyChildren a (timerChildren a))))))))

end Quic.OnAck.ARM64
