import Expected.QuicPacketBuildX86Platform
import Expected.QuicSpaceX86

namespace Quic.PacketBuild.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
open Quic.TPRead.Registered (readsImage)

def spaceText (b : Buffers) : Region := ⟨b.child .space,22⟩

structure SpaceImage {os : OS} (a : Invocation os) : Prop where
  valid : (spaceText a.b).Valid
  fixed : ∀ v, (spaceText a.b).Contains v → untouched os.profile a.b v
  child : readsImage a.initial.mem.read (a.b.child .space) (Space.Registered.image os.profile)
  executable : ∀ v, (spaceText a.b).Contains v → a.executable v ∧ canonical v = true

def spaceOS : OS → Space.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def spaceLoad {os : OS} (l : Load os.profile) : Load (spaceOS os).profile := by
  cases os <;> exact l

def spaceRaw (b : Buffers) (s t : Cpu) : Prop :=
  ∃ es : List Space.Registered.TraceEvent, es.length = 6 ∧ Space.X86_64.Fetched (b.child .space) s es t

end Quic.PacketBuild.X86_64
