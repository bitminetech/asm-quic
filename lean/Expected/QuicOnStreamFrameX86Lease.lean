import Expected.QuicOnStreamFrameX86Children


namespace Quic.OnStreamFrame.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnStreamFrame.Registered

variable {os : OS}

/-- Code images and instruction fetch grants. The machine arguments,
    queue ownership and return address are established at the call. -/
structure SegmentPlatform (a : Invocation os) (u : Cpu) : Prop where
  wrapperImage : readsImage u.mem.read a.calls.segment.actualEntry SegmentAdd.Registered.x86Image
  calleeImage : Quic.HeapAlloc.X86_64.HasImage a.calls.alloc.actualEntry u.mem

def SegmentLease (a : Invocation os) := ∀ u : Cpu,
  Immutable os.profile a.b u.mem.read a.initial.mem.read →
    SegmentPlatform a u

end Quic.OnStreamFrame.X86_64
