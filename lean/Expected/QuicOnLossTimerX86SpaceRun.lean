import Expected.QuicOnLossTimerX86Platform
import Expected.QuicSpaceX86
namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.OnLossTimer.Registered


def spaceOS : OS → Space.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def spaceLoad {os : OS} (l : Load os.profile) : Load (spaceOS os).profile := by
  cases os <;> exact l

def SpaceRun {os : OS} (l : Load os.profile) (s : Cpu) (es : List Space.Registered.TraceEvent)
    (t : Cpu) : Prop :=
  let m := Space.X86_64.registered (spaceOS os)
  m.admitted (spaceLoad l) s ∧ m.fetched (spaceLoad l) s es t

def spaceRaw (base : Address) (s t : Cpu) : Prop :=
  ∃ es : List Space.Registered.TraceEvent, es.length = 6 ∧
    Space.X86_64.Fetched base s es t

end Quic.OnLossTimer.X86_64
