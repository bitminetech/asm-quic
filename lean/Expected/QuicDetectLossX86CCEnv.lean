import Expected.QuicCCLostX86_64Baseline
import Expected.QuicStreamAckedRaw
import Expected.QuicDetectLossX86Invocation
import Expected.QuicDetectLossSites
import Expected.QuicDetectLossKids

namespace Quic.DetectLoss.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

def ccCode {os : OS} (l : Load os.profile) : Region := ⟨l.actualEntry,62⟩

structure CCEnv {os : OS} {l : Load os.profile} (a : Invocation os) (d : Children l) : Prop where
  installed : Installed os.profile (buffers a) (ccCode (d.load .congestion))
  image : CCLost.X86_64.memoryImage (d.load .congestion).actualEntry a.initial.mem = CCLost.X86_64.bytes
  executable : ∀ v, (ccCode (d.load .congestion)).Contains v → a.executable v ∧ canonical v = true

def ccOS : OS → CCLost.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def ccLoad {os : OS} (l : Load os.profile) : Load (ccOS os).profile := by
  cases os <;> exact l


/-- Raw fetched steps stop at the actual continuation. No status, frame,
    memory postcondition or prescribed path is assumed. -/
def ccOne {os : OS} (l : Load os.profile) (s t : Cpu) : Prop :=
  s.rip ≠ continuation l ∧
  s.ms = none ∧ ∃ i, CCLost.X86_64.fetch l.actualEntry s = some i ∧
    t = X86.step i s

def ccRaw {os : OS} (l : Load os.profile) (s t : Cpu) :=
  StreamAcked.Registered.Path (ccOne l) s t ∧ t.rip = continuation l

def CCRun {os : OS} (l : Load os.profile) (s : Cpu) (es : List CCLost.TraceEvent)
    (t : Cpu) : Prop :=
  CCLost.X86_64.LoadedEntry (ccOS os) (ccLoad l) s ∧ es = CCLost.X86_64.expectedTrace l.actualEntry s ∧
    CCLost.X86_64.Fetched l.actualEntry s es t ∧ ccRaw l s t

end Quic.DetectLoss.Machine.X86_64
