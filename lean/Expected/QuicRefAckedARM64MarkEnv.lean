import Expected.QuicRefAckedARM64Entry
import Expected.QuicRefAckedSites
import Expected.QuicStreamResetAckedARM64Baseline

namespace Quic.RefAcked.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

def markCode {os : OS} (l : Load os.profile) : Region := ⟨l.actualEntry,20⟩

structure MarkEnv {os : OS} {l : Load os.profile} (a : Invocation os) (d : Children l) : Prop where
  valid : (markCode (d.load .reset)).Valid
  state : (buffers a).ram.Disjoint (markCode (d.load .reset))
  stack : ((buffers a).stackRead os.profile).Disjoint (markCode (d.load .reset))
  separate : ((buffers a).code os.profile).Disjoint (markCode (d.load .reset))
  child : StreamResetAcked.ARM64.HasImage (d.load .reset).actualEntry a.initial.mem

def markOS : OS → StreamResetAcked.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def markLoad {os : OS} (l : Load os.profile) : Load (markOS os).profile := by
  cases os <;> exact l

def MarkRun {os : OS} (l : Load os.profile) (s : State) (es : List StreamResetAcked.Registered.TraceEvent)
    (t : State) : Prop :=
  let m := StreamResetAcked.ARM64.registered (markOS os)
  m.admitted (markLoad l) s ∧ m.fetched (markLoad l) s es t

def markRaw {os : OS} (l : Load os.profile) (s t : State) : Prop :=
  ∃ es, (StreamResetAcked.ARM64.registered (markOS os)).fetched (markLoad l) s es t

end Quic.RefAcked.ARM64
