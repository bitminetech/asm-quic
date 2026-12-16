import Expected.QuicDetectLossBatch
import Expected.QuicPersistentCongestionARM64Baseline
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

def pcCode {os : OS} (l : Load os.profile) : Region := ⟨l.actualEntry,108⟩

structure PCEnv {os : OS} {l : Load os.profile} (a : Invocation os) (d : Children l) : Prop where
  installed : Installed os.profile (buffers a) (pcCode (d.load .persistent))
  image : PersistentCongestion.ARM64.HasImage (d.load .persistent).actualEntry a.initial.mem
  wrapper : readsImage a.initial.mem.read8 (buffers a).entry (fetchImage os.profile)

/-- Raw fetched steps stop at the actual continuation. No status, frame,
    memory postcondition or prescribed path is assumed. -/
def pcOne {os : OS} (l : Load os.profile) (s t : State) : Prop :=
  s.pc ≠ continuation l ∧
  s.status = .Running ∧ ∃ i, (PersistentCongestion.ARM64.program l.actualEntry).fetchMem s.mem s.pc = some i ∧
    t = (PersistentCongestion.ARM64.program l.actualEntry).evalInst i s

def pcRaw {os : OS} (l : Load os.profile) (s t : State) :=
  StreamAcked.Registered.Path (pcOne l) s t ∧ t.pc = continuation l

def PCRun {os : OS} (a : Invocation os) (l : Load os.profile) (s : State) (es : List CCLost.TraceEvent)
    (t : State) : Prop :=
    PersistentCongestion.ARM64.Entry l.actualEntry s ∧
    PersistentCongestion.Linked.CallerImage l s.mem.read8 (PersistentCongestion.ARM64.conn s) ∧
    s.readReg64 (.gpr 30) = PersistentCongestion.Linked.returnPC l ∧
    PersistentCongestion.Linked.ExactSummary (PersistentCongestion.ARM64.before s)
      (batch a.input.x.history (scanResult a.input.x).lost) (s.mem.read64 (PersistentCongestion.ARM64.spanPtr s)) ∧
    es = PersistentCongestion.ARM64.observations l.actualEntry s ∧
    PersistentCongestion.ARM64.Fetched (PersistentCongestion.ARM64.program l.actualEntry) s es t ∧ pcRaw l s t

end Quic.DetectLoss.Machine.ARM64
