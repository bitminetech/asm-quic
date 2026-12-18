import Expected.QuicOnStreamFrameARM64Children


namespace Quic.OnStreamFrame.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnStreamFrame.Registered

variable {os : OS}

/-- Code images and instruction fetch grants. The machine arguments,
    queue ownership and return address are established at the call. -/
structure SegmentPlatform (a : Invocation os) (u : State) : Prop where
  wrapperImage : SegmentAdd.ARM64.HasImage a.calls.segment.actualEntry u.mem
  linked : readsImage u.mem.read8 a.calls.segment.actualEntry (SegmentAdd.Registered.fetchImage os.profile)
  calleeImage : Quic.HeapAlloc.ARM64.HasImage a.calls.alloc.actualEntry u.mem

def SegmentLease (a : Invocation os) := ∀ u : State,
  Immutable os.profile a.b u.mem.read8 a.initial.mem.read8 → (∀ v, u.mem.perm v = a.initial.mem.perm v) →
    SegmentPlatform a u

end Quic.OnStreamFrame.ARM64
