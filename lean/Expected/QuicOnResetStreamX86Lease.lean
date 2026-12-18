import Expected.QuicOnResetStreamX86Children
import Expected.QuicOnResetStreamKey


namespace Quic.OnResetStream.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnResetStream.Registered

variable {os : OS}

/-- Code images and instruction fetch grants. The machine arguments,
    queue ownership and return address are established at the call. -/
structure DropPlatform (a : Invocation os) (u : Cpu) : Prop where
  wrapperImage : readsImage u.mem.read a.calls.drop.actualEntry StreamDropRx.Registered.x86Image
  calleeImage : Quic.HeapFree.X86_64.HasImage a.calls.release.actualEntry u.mem
def DropLease (a : Invocation os) := ∀ u : Cpu,
  Immutable os.profile a.b u.mem.read a.initial.mem.read →
    DropPlatform a u

end Quic.OnResetStream.X86_64
