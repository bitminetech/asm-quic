import Expected.QuicDetectLossBatch
import Expected.QuicPersistentCongestionX86_64Baseline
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

def pcCode {os : OS} (l : Load os.profile) : Region := ⟨l.actualEntry,108⟩

structure PCEnv {os : OS} {l : Load os.profile} (a : Invocation os) (d : Children l) : Prop where
  installed : Installed os.profile (buffers a) (pcCode (d.load .persistent))
  image : PersistentCongestion.X86_64.memoryImage (d.load .persistent).actualEntry a.initial.mem = PersistentCongestion.X86_64.bytes
  executable : ∀ v, (pcCode (d.load .persistent)).Contains v → a.executable v ∧ canonical v = true

/-- Raw fetched steps stop at the actual continuation. No status, frame,
    memory postcondition or prescribed path is assumed. -/
def pcOne {os : OS} (l : Load os.profile) (s t : Cpu) : Prop :=
  s.rip ≠ continuation l ∧
  s.ms = none ∧ ∃ i, PersistentCongestion.X86_64.fetch l.actualEntry s = some i ∧
    t = X86.step i s

def pcRaw {os : OS} (l : Load os.profile) (s t : Cpu) :=
  StreamAcked.Registered.Path (pcOne l) s t ∧ t.rip = continuation l

def PCRun {os : OS} (a : Invocation os) (l : Load os.profile) (s : Cpu) (es : List CCLost.TraceEvent)
    (t : Cpu) : Prop :=
    PersistentCongestion.X86_64.Entry l.actualEntry s ∧
    PersistentCongestion.Linked.CallerImage l s.mem.read (PersistentCongestion.X86_64.conn s) ∧
    s.mem.readSize .q s.regs.rsp = PersistentCongestion.Linked.returnPC l ∧
    PersistentCongestion.Linked.ExactSummary (PersistentCongestion.X86_64.before s)
      (batch a.input.x.history (scanResult a.input.x).lost) (s.mem.readSize .q (PersistentCongestion.X86_64.spanPtr s)) ∧
    es = PersistentCongestion.X86_64.observations l.actualEntry s ∧
    PersistentCongestion.X86_64.Fetched l.actualEntry s es t ∧ pcRaw l s t

end Quic.DetectLoss.Machine.X86_64
