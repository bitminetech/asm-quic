import Expected.QuicRefLostARM64FindEnv
namespace Quic.RefLost.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered


def findOS : OS → RefStream.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def findLoad {os : OS} (l : Load os.profile) : Load (findOS os).profile := by
  cases os <;> exact l

def FindRun {os : OS} (l : Load os.profile) (s : State) (es : List RefStream.Registered.TraceEvent)
    (t : State) : Prop :=
  let m := RefStream.ARM64.registered (findOS os)
  m.admitted (findLoad l) s ∧ m.fetched (findLoad l) s es t

end Quic.RefLost.ARM64
