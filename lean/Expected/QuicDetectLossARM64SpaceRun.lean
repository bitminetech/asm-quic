import Expected.QuicDetectLossARM64SpaceEnv
namespace Quic.DetectLoss.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered


def spaceOS : OS → Space.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def spaceLoad {os : OS} (l : Load os.profile) : Load (spaceOS os).profile := by
  cases os <;> exact l

def SpaceRun {os : OS} (l : Load os.profile) (s : State) (es : List Space.Registered.TraceEvent)
    (t : State) : Prop :=
  let m := Space.ARM64.registered (spaceOS os)
  m.admitted (spaceLoad l) s ∧ m.fetched (spaceLoad l) s es t

end Quic.DetectLoss.Machine.ARM64
