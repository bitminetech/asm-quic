import Expected.QuicOnResetStreamARM64Children
import Expected.QuicOnResetStreamKey


namespace Quic.OnResetStream.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnResetStream.Registered

variable {os : OS}

/-- Code images and instruction fetch grants. The machine arguments,
    queue ownership and return address are established at the call. -/
structure DropPlatform (a : Invocation os) (u : State) : Prop where
  wrapperImage : StreamDropRx.ARM64.HasImage a.calls.drop.actualEntry u.mem
  calleeImage : Quic.HeapFree.ARM64.HasImage a.calls.release.actualEntry u.mem
def DropLease (a : Invocation os) := ∀ u : State,
  Immutable os.profile a.b u.mem.read8 a.initial.mem.read8 → (∀ v, u.mem.perm v = a.initial.mem.perm v) →
    DropPlatform a u

end Quic.OnResetStream.ARM64
