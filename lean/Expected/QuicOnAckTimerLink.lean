import Expected.QuicOnAckLinkedFacts
import Expected.QuicOnAckSampleLink
import Expected.QuicSetLossTimerRFCBaseline

namespace Quic.OnAck.Registered
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

variable {pr : Profile} {d : Calls pr}

def timerSite (pr : Profile) :=
  (Artifact.incoming (timerProfile pr))[2]'(by cases pr <;> decide)

structure TimerPlacement {pr : Profile} (d : Calls pr) where
  load : SetLossTimer.RFC9002.Registered.Load (timerProfile pr)
  site : load.site = timerSite pr
  slide : load.slide = (d (Call.timer.index pr)).slide

end Quic.OnAck.Registered
