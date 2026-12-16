import Expected.QuicDiscardSpaceSites
import Expected.QuicSetLossTimerRFCBaseline

namespace Quic.DiscardSpace.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002

def timerProfile : Profile → PTOPeriod.Linked.Profile
  | .linuxArm => .linuxArm
  | .windowsArm => .windowsArm
  | .macosArm => .macosArm
  | .linuxX86 => .linuxX86
  | .windowsX86 => .windowsX86
  | .macosX86 => .macosX86
  | .linuxRV => .linuxRV

def timerSite (pr : Profile) :=
  (Artifact.incoming (timerProfile pr)).headD ⟨"",0,[],[],none⟩

variable {pr : Profile} {l : Load pr}

/-- Loader identity for the timer and its own nested calls, in the same
    image as the discard wrapper. -/
structure TimerPlacement (d : Children l) where
  load : SetLossTimer.RFC9002.Registered.Load (timerProfile pr)
  site : load.site = timerSite pr
  slide : load.slide = (d.load .timer).slide

def timerBlock (pr : Profile) : Address × List UInt8 :=
  let k := timerSite pr
  let bytes := SetLossTimer.RFC9002.Registered.setup (timerProfile pr) k
  (Artifact.callPC (timerProfile pr) 0 k - BitVec.ofNat 64 bytes.length,
    bytes ++ k.call ++ k.continuation)

end Quic.DiscardSpace.Registered
