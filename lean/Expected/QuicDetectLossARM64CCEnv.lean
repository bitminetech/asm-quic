import Expected.QuicCCLostARM64Baseline
import Expected.QuicStreamAckedRaw
import Expected.QuicDetectLossARM64Invocation
import Expected.QuicDetectLossSites
import Expected.QuicDetectLossKids

namespace Quic.DetectLoss.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

def ccCode {os : OS} (l : Load os.profile) : Region := ⟨l.actualEntry,64⟩

structure CCEnv {os : OS} {l : Load os.profile} (a : Invocation os) (d : Children l) : Prop where
  installed : Installed os.profile (buffers a) (ccCode (d.load .congestion))
  image : CCLost.ARM64.HasImage (d.load .congestion).actualEntry a.initial.mem
  wrapper : readsImage a.initial.mem.read8 (buffers a).entry (fetchImage os.profile)

def ccOS : OS → CCLost.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def ccLoad {os : OS} (l : Load os.profile) : Load (ccOS os).profile := by
  cases os <;> exact l


/-- Raw fetched steps stop at the actual continuation. No status, frame,
    memory postcondition or prescribed path is assumed. -/
def ccOne {os : OS} (l : Load os.profile) (s t : State) : Prop :=
  s.pc ≠ continuation l ∧
  s.status = .Running ∧ ∃ i, (CCLost.ARM64.program l.actualEntry).fetchMem s.mem s.pc = some i ∧
    t = (CCLost.ARM64.program l.actualEntry).evalInst i s

def ccRaw {os : OS} (l : Load os.profile) (s t : State) :=
  StreamAcked.Registered.Path (ccOne l) s t ∧ t.pc = continuation l

def CCRun {os : OS} (l : Load os.profile) (s : State) (es : List CCLost.TraceEvent)
    (t : State) : Prop :=
  CCLost.ARM64.LoadedEntry (ccOS os) (ccLoad l) s ∧ es = CCLost.ARM64.expectedTrace l.actualEntry s ∧
    CCLost.ARM64.Fetched (CCLost.ARM64.program l.actualEntry) s es t ∧ ccRaw l s t

end Quic.DetectLoss.Machine.ARM64
