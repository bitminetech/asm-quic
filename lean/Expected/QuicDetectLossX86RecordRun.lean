import Expected.QuicDetectLossX86RecordEnv
namespace Quic.DetectLoss.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered


def recordOS : OS → RecordAt.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def recordLoad {os : OS} (l : Load os.profile) : Load (recordOS os).profile := by
  cases os <;> exact l

def RecordRun {os : OS} (l : Load os.profile) (s : Cpu) (es : List RecordAt.Registered.TraceEvent)
    (t : Cpu) : Prop :=
  let m := RecordAt.X86_64.registered (recordOS os)
  m.admitted (recordLoad l) s ∧ m.fetched (recordLoad l) s es t

end Quic.DetectLoss.Machine.X86_64
