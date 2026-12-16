import Expected.QuicRefAckedX86FindEnv
namespace Quic.RefAcked.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered


def findOS : OS → RefStream.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def findLoad {os : OS} (l : Load os.profile) : Load (findOS os).profile := by
  cases os <;> exact l

def FindRun {os : OS} (l : Load os.profile) (s : Cpu) (es : List RefStream.Registered.TraceEvent)
    (t : Cpu) : Prop :=
  let m := RefStream.X86_64.registered (findOS os)
  m.admitted (findLoad l) s ∧ m.fetched (findLoad l) s es t

end Quic.RefAcked.X86_64
