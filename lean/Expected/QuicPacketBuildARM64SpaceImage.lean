import Expected.QuicPacketBuildARM64Platform
import Expected.QuicSpaceARM64

namespace Quic.PacketBuild.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
open Quic.TPRead.Registered (readsImage)

def spaceText (b : Buffers) : Region := ⟨b.child .space,28⟩

structure SpaceImage {os : OS} (a : Invocation os) : Prop where
  valid : (spaceText a.b).Valid
  fixed : ∀ v, (spaceText a.b).Contains v → untouched os.profile a.b v
  child : Space.ARM64.HasImage (a.b.child .space) a.initial.mem

def spaceOS : OS → Space.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def spaceLoad {os : OS} (l : Load os.profile) : Load (spaceOS os).profile := by
  cases os <;> exact l

def spaceRaw (b : Buffers) (s t : Arm64.State) : Prop :=
  ∃ es : List Space.Registered.TraceEvent, es.length = 7 ∧
    Quic.Rd8.ARM64.Fetched (Space.ARM64.program (b.child .space)) s es t

end Quic.PacketBuild.ARM64
