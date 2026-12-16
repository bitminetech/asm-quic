import Expected.QuicRefAckedX86Entry
import Expected.QuicRefAckedSites
import Expected.QuicStreamResetAckedX86Baseline

namespace Quic.RefAcked.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

def markCode {os : OS} (l : Load os.profile) : Region := ⟨l.actualEntry,7⟩

structure MarkEnv {os : OS} {l : Load os.profile} (a : Invocation os) (d : Children l) : Prop where
  valid : (markCode (d.load .reset)).Valid
  state : (buffers a).ram.Disjoint (markCode (d.load .reset))
  stack : ((buffers a).stackRead os.profile).Disjoint (markCode (d.load .reset))
  separate : ((buffers a).code os.profile).Disjoint (markCode (d.load .reset))
  child : readsImage a.initial.mem.read (d.load .reset).actualEntry StreamResetAcked.X86_64.byteImage
  executable : ∀ v, (markCode (d.load .reset)).Contains v → a.executable v ∧ canonical v = true


def markOS : OS → StreamResetAcked.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def markLoad {os : OS} (l : Load os.profile) : Load (markOS os).profile := by
  cases os <;> exact l

def MarkRun {os : OS} (l : Load os.profile) (s : Cpu) (es : List StreamResetAcked.Registered.TraceEvent)
    (t : Cpu) : Prop :=
  let m := StreamResetAcked.X86_64.registered (markOS os)
  m.admitted (markLoad l) s ∧ m.fetched (markLoad l) s es t

def markRaw {os : OS} (l : Load os.profile) (s t : Cpu) : Prop :=
  ∃ es, (StreamResetAcked.X86_64.registered (markOS os)).fetched (markLoad l) s es t

end Quic.RefAcked.X86_64
