import Expected.QuicDetectLossARM64RecordEnv
namespace Quic.DetectLoss.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered


def recordOS : OS → RecordAt.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def recordLoad {os : OS} (l : Load os.profile) : Load (recordOS os).profile := by
  cases os <;> exact l

def RecordRun {os : OS} (l : Load os.profile) (s : State) (es : List RecordAt.Registered.TraceEvent)
    (t : State) : Prop :=
  let m := RecordAt.ARM64.registered (recordOS os)
  m.admitted (recordLoad l) s ∧ m.fetched (recordLoad l) s es t

end Quic.DetectLoss.Machine.ARM64
