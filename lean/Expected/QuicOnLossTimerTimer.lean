import Expected.QuicOnLossTimerRegions
import Expected.QuicSetLossTimerRFCBaseline

namespace Quic.OnLossTimer.Registered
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


inductive ArmSite where
  | loss | probe
  deriving DecidableEq

def ArmSite.index : ArmSite → Fin 10
  | .loss => 3
  | .probe => 9

def timerSite (pr : Profile) (k : ArmSite) :=
  (Artifact.incoming (timerProfile pr))[match k with | .loss => 3 | .probe => 4]?.getD
    ⟨"",0,[],[],none⟩

/-- Both rearming sites use the same loaded timer image. The placement
    records the selected call, slide and nested relocation identities. -/
structure TimerPlacement {pr : Profile} (d : Calls pr) (k : ArmSite) where
  load : SetLossTimer.RFC9002.Registered.Load (timerProfile pr)
  site : load.site = timerSite pr k
  slide : load.slide = (d k.index).slide

def timerBlock (pr : Profile) (k : ArmSite) : Address × List UInt8 :=
  let site := timerSite pr k
  let bytes := SetLossTimer.RFC9002.Registered.setup (timerProfile pr) site
  (Artifact.callPC (timerProfile pr) 0 site - BitVec.ofNat 64 bytes.length,
    bytes ++ site.call ++ site.continuation)

end Quic.OnLossTimer.Registered
