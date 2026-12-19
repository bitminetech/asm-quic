import Expected.QuicOnLossTimerARM64Platform
import Expected.QuicSpaceARM64
namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnLossTimer.Registered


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

def spaceRaw (base : Address) (s t : State) : Prop :=
  ∃ es : List Space.Registered.TraceEvent, es.length = 7 ∧
    Rd8.ARM64.Fetched (Space.ARM64.program base) s es t

end Quic.OnLossTimer.ARM64
